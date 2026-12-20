"""Exact small controls specific to five marked squares, v28. No exhaustive search."""
import sympy as S
from functools import reduce
from math import gcd,prod
s,z=S.symbols('s z')
a=s+1; b=s+4;c=s*s-4; C=8**8; q0,q1,q3,q4=b-2*z,a-z,a+z,b+2*z
B=a*a*((2-s)*b)**8
Q,R=S.div(C-B,s*s*(s+2)**2,s,domain=S.ZZ); assert R==0 and S.degree(Q,s)==14
K=a*b*c*Q; assert S.degree(K,s)==18
F=[3*c*z*z*B,3*c*z*z*(C-B),C*a*a*q0*q4,-C*b*b*q1*q3]; assert S.expand(sum(F))==0
assert S.simplify(S.diff(b*b-4*a*a,s)+6*s)==0 and S.expand(b*b-4*a*a+3*c)==0
assert S.degree(B,s)==18 and not S.cancel(S.diff(F[2]/F[3],z))==0
assert S.gcd(Q,S.diff(Q,s))==1 and Q.subs(s,0)*Q.subs(s,-2)!=0
fn=S.lambdify((s,z),F,'math'); Qn=S.lambdify(s,Q,'math')
checked=0
for m in range(3,404):
    y=[m+i for i in range(5)]; si=y[2]**2; zi=2*m+4; ai=si+1; bi=si+4;ci=si**2-4
    fs=fn(si,zi); g=reduce(gcd,fs);P0=abs(prod(y)*zi*ai*bi*ci*Qn(si))
    assert all(fs) and sum(fs)==0 and C*ai*bi*prod(y[i] for i in (0,1,3,4))%g==0
    assert 3*C*abs(ai*bi*ci*zi)%g==0
    assert 6*C*P0%g==0
    checked+=1
print('symbolic identity, squarefree auxiliary cofactor, dominance derivative and 401 signed-consecutive controls: PASS')
print('401 controls test the arithmetic identities and the content divisibilities only; no emptiness test or independent proof of the external upper height inequality.')
