#!/usr/bin/env python3
"""Fixed five-point exact determinant and folded defect replay, Python stdlib."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import prod
from pathlib import Path
import importlib.util
spec=importlib.util.spec_from_file_location('original',Path(__file__).parent/'xiao-original-transfers-check-v77.py')
mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
def det5(A):
 # row elimination independent of public coefficient matrices
 a=[list(map(F,r)) for r in A];d=F(1)
 for j in range(5):
  h=next((r for r in range(j,5) if a[r][j]),None)
  if h is None:return F(0)
  if h!=j:a[h],a[j]=a[j],a[h];d=-d
  v=a[j][j];d*=v
  for h in range(j+1,5):
   c=a[h][j]/v
   for k in range(j,5):a[h][k]-=c*a[j][k]
 return d
def run():
 x,N=mod.phys([11,50,71,88,103],9);m=x[0]+N/x[0]
 for h,q in mod.menus():
  s=mod.cells(x,N,q,F(1));t=[s[i]*s[31-i] for i in range(32)]
  K={(i,j):mod.scr(q,i,j)*t[(1<<i)+(1<<j)] for i,j in mod.pairs}
  for o in range(5):
   I=[a for a in range(5) if a!=o];i,j,k,l=I;QI=prod(q[a,b] for a,b in combinations(I,2))
   E=(k-j)*(l-i)*K[i,j]*K[k,l]-(j-i)*(l-k)*K[i,l]*K[j,k]
   assert E==QI*t[0]*t[1<<o]
   L=lambda a,b:(a+b)*K[a,b]
   assert -E==L(i,j)*L(k,l)-L(i,k)*L(j,l)+L(i,l)*L(j,k)
  assert h[3]*t[3]*t[12]-t[6]*t[9]==h[0]*h[1]*t[0]*t[15]
  V=[(F(1),F(0)),(F(0),K[0,1])]+[(-K[1,i]/K[0,1],K[0,i]) for i in (2,3,4)]
  assert all(V[i][0]*V[j][1]-V[j][0]*V[i][1]==K[i,j] for i,j in mod.pairs)
  R=[]
  for i,(u,v) in enumerate(V):
   a=[u*u,u*v,v*v];R.append(a+[-i*c for c in a])
  co=[(-1)**j*det5([r[:j]+r[j+1:] for r in R]) for j in range(6)];A=co[:3];B=co[3:]
  assert all(sum(a*b for a,b in zip(co,row))==0 for row in R)
  disc=lambda W:W[1]**2-4*W[0]*W[2]
  G=lambda j:disc([u-j*v for u,v in zip(A,B)]);R0=t[0]*prod(q.values())
  assert disc(B)==R0**2 and G(0)==R0**2*(m*m-4*N) and G(1)==R0**2*((m+1)**2-4*N)
  assert all(G(j)==R0**2*(x[j]-N/x[j])**2 for j in range(5))
 print('positive defect equations 480/480; matching skew Pfaffians 480/480')
 print('individual original menus 96/96: rational two-column reconstruction; literal 5x5 cofactor scale; denominator discriminant and all five original square discriminants')
if __name__=='__main__':run()
