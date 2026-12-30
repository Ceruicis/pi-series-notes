"""Independent shifted-edge sums and four harmonic derivatives. Requires mpmath."""
import mpmath as m
from math import prod
m.mp.dps=83
h=m.mpf('.5')
def check(lhs,rhs):
    assert abs(lhs-rhs)<m.mpf('1e-64')*max(1,abs(rhs)),(lhs,rhs)
def along(a,b,t,N=220):
    s=0;k=1
    for n in range(N):
        x=a*n+t;y=m.mpf(b*n)
        for axis in [0]*a+[1]*b:
            if axis:x,y=y,x
            w=x+y;u=3*x-y;v=3*y-x
            s+=k*y*y*(10*x+2*y+1)/(v-h)
            k*=-(w+h)*(u+h)*(u+h+1)*(u+h+2)/(32*(w+1)*(x+1)**2*(v-h))
            x+=1
            if axis:x,y=y,x
    return s
def r(t):return 32**t*m.gamma(1+t)**3/(m.sqrt(2)*m.pi**2*m.rf(h,3*t))
def side(t):
    a=[h+t,(h-t)/3,(1+h-t)/3,(2+h-t)/3]
    b=[1+t,1+h-3*t,1]
    z=m.mpf(27)/32
    return (1+2*t)*m.hyper(a,b,z)+10*z*prod(a)/prod(b)*m.hyper([i+1 for i in a],[i+1 for i in b],z)
def harm():
    S=[0]*5;k=1
    H=[[m.mpf(0)] for _ in range(5)]
    for j in range(1,4*80+1):
        for l in range(1,5):H[l].append(H[l][-1]+1/m.mpf(j)**l)
    for n in range(80):
        d=[1]
        G=[0]
        for l in range(1,5):
            T=H[l]
            L=(1+3**l+(-1)**l)*(2**l*T[4*n]-T[2*n])-T[2*n]-2*T[n]-m.mpf(2*n+1)**(-l)
            G.append((-1)**(l-1)*L)
            d.append(sum(G[u]*d[l-u] for u in range(1,l+1))/l)
        P=[1344*n**3+944*n**2+156*n+9,2016*n**2+944*n+78,816*n+156,72]
        for l in range(5):S[l]+=k*sum(P[i]*d[l-i] for i in range(min(l+1,4)))
        k*=((n+h/2)*(n+3*h/2))**3/(64*(n+1)**5*(n+3*h))
    for j,u in enumerate(m.taylor(r,0,4)):
        check(S[j],128*u)
if __name__=='__main__':
    for t in [m.mpf(0),m.mpf(1)/17,-m.mpf(1)/20,m.mpc('.024','.06'),m.mpf('.25')]:
        for a,b in [(1,1),(1,2),(1,3),(1,4),(2,7),(3,7)]:
            check(along(a,b,t),r(t))
        check(side(t),m.sqrt(2)*32**t*m.cospi(t)*m.gamma(1+t)*m.rf(1+h,-3*t)/m.gamma(1-t)**2)
    harm()
    print('OK: 30 shifted rays, 5 boundary values, Taylor orders 0 through 4')
