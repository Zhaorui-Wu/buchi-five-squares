from fractions import Fraction as Fr
from itertools import combinations
from math import gcd,isqrt,prod
import sympy as S

s,z=S.symbols("s z"); C=8**8
Q=lambda i:s+(i-2)*z+(i-2)**2
a,d=s+1,s+4; g=s**2-4;b=a**2*(s-2)**8*d**8
q,r=S.div(C-b,s**2*(s+2)**2,s)
assert r==0 and S.degree(q,s)==14 and q.subs(s,0)==q.subs(s,-2)==9437184
K=a*d*g*q
f=(3*g*z**2*b,3*g*z**2*(C-b),C*a**2*Q(0)*Q(4),-C*d**2*Q(1)*Q(3))
assert S.expand(sum(f))==0 and S.degree(K,s)==18
der=S.factor(S.diff(f[2]/f[3],z))
assert S.cancel(der-6*z*(s-2)*a**2*(s+2)/(d**2*((s+1)**2-z**2)**2))==0
assert 5+2+2*S.degree(K,s)==43 and Fr(1,2)>43*Fr(1,1000)
# Independent intersection matrix and its three types of character eigenvectors.
V=range(32)
M=[[(-2 if i==j else int((i^j).bit_count() in (1,5))) for j in V] for i in V]
def chi(m,s):return (-1)**((m&s).bit_count()%2)
for w,e in [(0,4),(2,0),(4,-4)]:
 for inds in combinations(range(5),w):
  m=sum(1<<k for k in inds)
  assert all(sum(M[i][j]*chi(m,j) for j in V)==e*chi(m,i) for i in V)
u=sum(1<<i for i in [0,1,2,4]);v=sum(1<<i for i in [0,2,3,4]);assert (u^v).bit_count()==2
# G8b: symbolic destination y²=x(x+2)(x+6) for Q_i in a generic arithmetic progression.
S0,D=S.symbols("A D"); rr=lambda i:S0+i*D
xx=6*rr(0)/rr(4)
ysq=24**2*rr(0)*rr(1)*rr(2)/rr(4)**3
assert S.cancel(ysq-xx*(xx+2)*(xx+6))==0
print('F sum=0; deg(B1 quotient,K)=(14,18); Q(0)=Q(-2)=9437184.')
print('Independent nonzero ratio derivative:',der)
print('Primitive split exponent 43; physical direction gives 1/2; epsilon 1/1000 strictly sufficient.')
print('All 16 weight 0,2,4 sign characters tested on all 32 lines; elliptic projection identity exact.')
