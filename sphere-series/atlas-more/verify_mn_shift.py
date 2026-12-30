"""Exact algebraic checks, followed by numerical regression tests for mn_shift_zh.md."""
from fractions import Fraction
from math import prod
from mpmath import mp
import sympy as sp
from mn_wz import P
from mn2_wz import f,g
def algebra():
    x,y,v=sp.symbols('x y v')
    Q=120*y*y+34*y+3
    assert sp.expand(g(x,y)-(2*y+1)**2*Q+4*x**2*(208*y*y+134*y+19)+32*x**4)==0
    assert sp.expand(Q-4*(208*y*y+134*y+19)+(2*y+1)*(356*y+73))==0
    for d,expected in [(4,-16),(6,8)]:
        z=sp.Rational(1,d)
        assert sp.simplify((sp.sin(sp.pi*z)/z)**2*g(z,0)/(1-z*z))==expected
    assert all(t>=0 for t in sp.Poly(5*(1+v)*(4+v)**2-2*(1+4*v)*(1+9*v)-5*v*(v-4)**2,v).all_coeffs())
    h=sp.Rational(1,2)
    assert sp.simplify(2*sp.rf(h,1)*sp.rf(h,3*h)**2/(sp.gamma(1+h)**2*sp.gamma(2)*sp.gamma(3))-2/sp.pi**2)==0
    def lj(j):
        return Fraction((-1)**j*(2+2**j+4**j-(2**j-1)*(2**j+2*3**j)),j)
    assert lj(3)==120 and 16*lj(2)/6==Fraction(-176,3)
    assert Fraction(16**3,6)==Fraction(2048,3)
    print('Terminal values, growth majorant and coefficient reductions verified.')
def close(z,w):
    assert abs(z-w)<mp.mpf('1e-53')*(1+abs(w)),(z,w)
def kernel(i,x,y):
    H=lambda z:mp.gamma(z+mp.mpf('.5'))/mp.sqrt(mp.pi)
    D=lambda z:mp.gamma(z+1)
    if i==1:
        return (mp.cospi(x)*prod(H(t) for t in (x+y,2*x+y,3*x+y,y-x,3*x))/
                prod(D(t) for t in (x,y,x+y,2*x+y,4*x+y)))
    return (mp.cospi(2*x)*mp.cospi(3*x)*prod(H(t)for t in (2*y,y,y-3*x,y-2*x,y+2*x,y+3*x))/
                (4**int(y)*prod(D(t)for t in (y,y-x,y+x,2*y-x,2*y+x))))
def slanted(i,a,b,s,num):
    def segment(n):
        x=a*n+s;y=mp.mpf(b*n);res=mp.zero
        for _ in range(b):
            u=x*(6*x+4*y+1) if i==1 else g(x,y)/((2*y+1-x)*(2*y+1+x))
            res+=u*kernel(i,x,y)
            y+=1
        for _ in range(a):
            if i==1:z=y*P(x,y)/(32*(y-x-.5)*(2*x+y+1)*mp.rf(4*x+y+1,3))
            else:z=y*(y-x)*(2*y-x)*f(x,y)/(mp.rf(y-3*x-2.5,3)*mp.rf(y-2*x-1.5,2))
            res+=z*kernel(i,x,y)
            x+=1
        return res
    w=mp.fsum(segment(j)for j in range(num))
    t=2 if i==1 else 16*(3*mp.cospi(2*s)-1)
    close(w*mp.pi**2,t)
    normalized=(2*mp.fac(s)**2*mp.fac(2*s)*mp.fac(4*s)/(mp.pi**2*mp.rf(.5,2*s)*mp.rf(.5,3*s)**2)
                if i==1 else 32*s**2*(mp.sinpi(s)**(-2)-3))
    close(w/kernel(i,s,0),normalized)
def harmonics(rmax=5):
    total=[mp.zero]*(rmax+1);a=mp.one;short=mp.zero
    for n in range(92):
        y=mp.mpf(n);d=2*y+1;Q=120*y*y+34*y+3
        L=[mp.zero]
        for r in range(1,rmax+1):
            z=mp.fsum(mp.mpf(k)**(-2*r) for k in range(1,n+1))
            w=z+mp.fsum(mp.mpf(k)**(-2*r)for k in range(n+1,2*n+1))
            L.append(z+w+d**(-2*r)-(4**r+9**r)*(4**r*w-z))
            if r==1:
                short+=a*(Q*(14*z-51*w)-(356*y+73)/d)
        e=[mp.one]
        for r in range(1,rmax+1):
            e.append(mp.fsum(e[r-j]*L[j]for j in range(1,r+1))/r)
        for r in range(rmax+1):
            z=Q*e[r]
            if r:z-=4*(208*y*y+134*y+19)*e[r-1]/d**2
            if r>1:z-=32*e[r-2]/d**2
            total[r]+=a*z
        a*=(y+.5)**3*(y+.25)*(y+.75)/(16*(y+1)**5)
    close(total[0],32/mp.pi**2)
    close(total[1],-mp.mpf(256)/3)
    close(short,total[1])
    for r in range(2,rmax+1):close(total[r],64*(2*r-1)*mp.zeta(2*r)/mp.pi**2)
if __name__=='__main__':
    algebra()
    mp.dps=79
    harmonics()
    print('Numerical checks of the unshifted sum and orders 2,4,6,8,10 passed.')
    for i,a,b,num in [(1,1,5,69),(2,1,4,28),(2,1,3,54)]:
        for s in [mp.mpf('0.081'),mp.mpc('-0.07','0.02')]:
            slanted(i,a,b,s,num)
        print('Continuous check passed for family',i,'direction',a,b)
