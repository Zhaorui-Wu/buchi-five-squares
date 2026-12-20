"""Integer inequalities only. No enumeration of integer windows."""
from math import ceil, factorial, isqrt, lcm, prod
from fractions import Fraction as F

assert __debug__
A=1<<200
R=1<<1104
n=18
sigma=F(800514,10**6)
b=int(sigma*A)-20
T=4281*A//10**7
Delta=405*A//10**6
mu=23*A//10**6
delta0=ceil(F(A,1<<40))
delta1=ceil(F(24965*A,10**9))
assert 2*F(1021,2550)>=sigma
# At r=1. The gain can only increase as r decreases.
assert 5*b>=4*A+6*T+20
assert 5*n*T<A
assert 34*delta0+Delta+1+mu+36<=T
assert 68*delta0+delta1+3<=T
assert (56*ceil(F(172*A,51))*factorial(34)*135092**34+A)<R//2
assert factorial(16)*3708157940256**17<R**2

ws=[1+21*j for j in range(1,18)]
g0=ceil(A*(2+21*F(70,51)))
L=lcm(*ws)
g=(g0//L+1)*L
assert g0<g and all(g%w==0 and g>w*Delta for w in ws)
e=39*ceil(g0*factorial(17)*F(g,Delta)**17/prod(ws))
assert e.bit_length()==411
assert 19*e*factorial(16)*(e+1)**16<R**10
assert 22*e*factorial(17)*(e+1)**17+R<R**11
D=e//(mu+1)
assert D.bit_length()==227
assert (2*D-1).bit_length()==228
print("first projection degree",e)
print("individual factor cutoff",D)

# Three steps as in components.md, enlarged localized support as in pencils.md.
a=44+(2*D+1)*(2*D+2)
s=3
logk=40*(1104+(228<<422))
c=(4*s+2)*(2*s+3)*a
d=c*n
v=2*isqrt((6*d).bit_length())+3
z=12+8*logk
lu=((4*s+14)*d+10*(s+2))*z
le=(4*s+12)*z
lw=2+c*(n.bit_length()+1)*n*n*v*v+d*((128*n**3*v**2*d**4).bit_length()+4*le)
lm=lu+1+2*lw
ll=(200*(7+3*lm)+200*n*n)*530*(84*n+94+max(2000,n))
lf=2*(14+8*logk+ll+2+lu)
top=(lf+2).bit_length()
assert top==943 and (1<<top)>max(lf+2,(228<<426)+2)
print("three-step T3 argument",top)
