"""Symbolic checks for elliptic_low_zh.md. No atlas or external input."""
import sympy as S
u,v,f,g,a,c,y,d=S.symbols('u v f g a c y D')
A=u*(u-1)
s=(1-u)/(v-u)
t=v*s
ga=f*(v-1)/(a**2*v**2)
gm=f**7*(v-1)/(c**6*v**4)
def same(X,Y=0):
    H=S.cancel(X-Y)
    assert H==0,S.factor(H)
def ell(x,y,z):
    return t*(1-t)*(1-x-y)*(1-z)
x=A/g;z=f*u/y
same((x*y*z).subs(g,ga),-a**2*t**2*(1-t)**2/(s*(1-s)**3))
R=f*v*A*y*(y-f*u)*(A-g+g*y)
same((ell(x,y,z)-R*(a*v/(f*(v-u)*y))**2).subs(g,ga))
X=g*A*y
same(f*v*X*(X-f*g*u*A)*(X-A*(g-A)),R*(g*A)**2)
x=A/(g*d**2);z=f*u*d
same((x*z**7/d**5).subs(g,gm),-c**6*t**4*(1-t)**8/(s**3*(1-s)**9))
T=f*v*A*(1-z)*(A-g*d*(d-1))
same((ell(x,1/d,z)-T*(c**3*v**2/(f**4*d*(v-u)))**2).subs(g,gm))
X=-g*A*(1-z)
same(f*v*X*(X**2+g*A*(2-f*u)*X+g*A**2*(g*(1-f*u)-f**2*u**2*A)),T*(g*A*f*u)**2)
print('Two changes of variables and Weierstrass equations verified.')
def r(Y,G):return R.subs({y:Y,g:G})
def w(Y,G):return T.subs({d:Y,g:G})
same(r(1-u,-f/(1+f)),f*v*(1+f)*A**2*(u-1/(1+f))**2)
same(r(1+(f-1)*u,f/(f-1)**2),f*v*(1-f)*A**2*(u+1/(f-1))**2)
same(r(1/u,1/f),-f**2*v*(u-1)**2*(u**2-1/f)**2/u**2)
same(r(f/u,g),-f**3*v*(u-1)**2*(u+1)*(u**3-u**2-g*u+g*f)/u**2)
same(r(-1/(u-1),g),f*v*u**2*(1+f*A)*((u-1)**2-g)/(u-1)**2)
same(w(-1/(u-1),g),f*v*u**2*((1+f)*u-1)*((u-1)**3-g)/(u-1)**2)
same(w(u/f,2*f**2/(1+f)),f*v*(1-f)/(1+f)*u**2*(u-1)**2*(u+1)**2)
same(w(1+(1/f-1)*u,f**2*(2-f)/(1-f)**3),f*v*A**2*(u+1/(1-f))**2)
print('Exceptional affine and fractional-linear cases verified.')
