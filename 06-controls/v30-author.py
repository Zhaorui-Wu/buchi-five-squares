from math import log, lgamma, comb
import sympy as S
x,y,z=S.symbols('x y z')
fs=[(1-i)*x**2+i*y**2+i*(i-1) for i in range(5)]
l1=lambda f:sum(abs(c) for c in S.Poly(f,x,y).coeffs())
assert [l1(f) for f in fs]==[1,1,5,11,19]
assert S.Poly(fs[2]*fs[3]*fs[4],x,y).total_degree()==6
assert l1(fs[2]*fs[3]*fs[4])+1<=1046
for j in range(5):
 for k in range(5):
  if j!=k: assert sum(abs(v) for v in S.Poly(z**2*fs[k]-fs[j],x,y,z).coeffs())<=38
for j in range(5):
 for t in range(2,9):
  slopes={sum((1 if ((s>>i)&1)==0 else -1)*t**i for i in range(5)) for s in range(32) if ((s>>j)&1)==0}
  assert len(slopes)==16 and 0 not in slopes
A=10**16*13**5; Bbase=2*10**15*14**5+1
assert A>Bbase
for e in [2**20,2**24,2**28]:
 d=8*e; u=8*d*d+10; D=16*e
 assert 4*(comb(d,2)+d+1)<u
 L=(D+1)**2*log(2)+lgamma(e+9)+8*e*log(2)+8*e*log(1+17*u**4)
 assert L+1<e**3
 assert 115*D**4*(log(2*D)+L)<e**12
 assert log(2)+lgamma(2*D+1)+2*D*(L+log(D*(D+1)**2))<e**12
print('surface f_i l1: 1,1,5,11,19; canonical relation l1:',l1(fs[2]*fs[3]*fs[4])+1)
print('5*7 signed boundary slope controls: 16 distinct nonzero in each normalized list')
print('fivefold tower bases A, B:', A, Bbase, 'A>B', A>Bbase)
print('three scaled sanity cases 2^20,2^24,2^28 checked; NOT physical enumeration or verification of external theorems')
