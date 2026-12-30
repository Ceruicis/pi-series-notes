"""Exact optional verification of the pole construction in the K- appendix."""
import sympy as sp
from sympy.polys.fields import field
from sympy import QQ
if not __debug__:raise SystemExit('Run without -O.')
R,u,p,s=field('u,p,s',QQ)
r=(s*u**2-1)/(u**2-1)
v0=2*u*(s-1)*(s*u**2-s*u-1)/((u-1)*(s**2*u**3-s**2*u**2-2*s*u+u+1))
a=1/((1-s)*v0**2)
b=1+2*a*v0*(r*u-s)
c=(1-r)**2/(1-s)
D=4*s*(r-s)/r**2
x=a*(p-1)*(p-s)**2/p**2
y=b*(p-1)**2*(p-s)/(p**2*(p-r))
z=c*(p-s)/(p-r)**2
d=D*p*(p-r)/(p-s)**2
t=(1-s)/(p-s)
J=(p-r)*(p-s)+v0*(r*u*(p-s)-s*(p-r))
assert p**2*(p-r)**2*(1-x-y-z)+(p-1)*a*J**2==0
assert (1-d)*(p-s)**2-((1-2*s/r)*p+s)**2==0
assert x**2*y**2*z**3*d**8-t*(1-t)**6*(a*b*(1-r)**3*D**4/(1-s)**2)**2==0
L=QQ.algebraic_field(sp.sqrt(2))
R,u,p=field('u,p',L)
r2=R(L.from_sympy(sp.sqrt(2)))
l=1+r2
s=1/(u*(l-r2*u))
r=(s*u**2-1)/(u**2-1)
v0=2*u*(s-1)*(s*u**2-s*u-1)/((u-1)*(s**2*u**3-s**2*u**2-2*s*u+u+1))
a=1/((1-s)*v0**2);b=1+2*a*v0*(r*u-s);c=(1-r)**2/(1-s);D=4*s*(r-s)/r**2
assert a*b*(1-r)**3*D**4/(256*(1-s)**2)+l**(-10)==0
v=v0*p/(p-s); w=(u*u-1)*(p-r)/(u*(p-s));t=(1-s)/(p-s)
assert w-(u-1)*(l-(u-1)*v/l)==t-u*w+u**2-1==0
X=[a*(p-1)*(p-s)**2/p**2,b*(p-1)**2*(p-s)/(p**2*(p-r)),c*(p-s)/(p-r)**2,D*p*(p-r)/(p-s)**2]
Y=[(1-t)/(t*v**2),-l**2*(1-t)**2/(u**3*v**2*w),t*u**2/w**2,4*v*w/l**3]
assert all(x-y==0 for x,y in zip(X,Y))
print('K- appendix checked over Q(sqrt(2)).')
