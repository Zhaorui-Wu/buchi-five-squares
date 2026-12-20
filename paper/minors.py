#!/usr/bin/env python3
"""Xiao public arXiv 2412.16740v3 Prop 7.2 sole 9-minor, before/after the two forced rows."""
import sympy as s
from functools import lru_cache
b,c,d,e,f,g,A,B,C,D,E=s.symbols('b1 b2 b3 d1 d2 g t1 t2 t4 t8 t15',nonzero=True)
def matrix(b7,b8):
 return [
 {6:-C,8:b*2/c*B,9:-e*A},
 {3:e*D,6:-c*2/b*C,8:B},
 {0:-f*B,1:c*2/d*C,4:-D},
 {1:C,4:-d*2/c*D,9:f*E},
 {4:g*A,5:-b*f*B,7:2/d*C},
 {3:g*E,5:d*B,7:-3/f*2/b*C},
 {0:g*A,2:-3/e*2/b7*C,5:b8*D},
 {2:2/b8*C,5:-b7*e*D,8:g*E},
 {1:-c*g*A,2:f*3/e*B,7:-D},
 {2:B,6:c*g*E,7:-e*3/f*D}]
def minor(M,rows,cols):
 k=len(rows);z=0
 @lru_cache(None)
 def sub(i,jj):
  if i==k:return 1
  return sum((-1)**p*M[rows[i]][j]*sub(i+1,jj[:p]+jj[p+1:])for p,j in enumerate(jj)if j in M[rows[i]])
 return s.factor(sub(0,tuple(cols)))
for name,M in [('as_printed',matrix(b,d)),('corrected',matrix(d,b))]:
 for j in (0,1):
  a=minor(M,list(range(1,10)),[i for i in range(10)if i!=j]);print(name,'M1'+str(j+1),a)
  if name=='as_printed' and j==1:assert s.factor(a-(2/b)*(2/d)*(b-d)**2*c*g**3*f**2*A*E**3*B**2*C*D**2)==0
  else:assert a==0

M=matrix(d,b); sy=[b,c,d,e,f,g,A,B,C,D,E]; zero={i:1 for i in sy};R={0:s.Integer(1)};S={}; conflicts=[]
for _ in range(25):
 for i,r in enumerate(M):
  for j,v in r.items():
   m=s.cancel(v/v.subs(zero));
   if i in R and j not in S:S[j]=s.cancel(m/R[i])
   if j in S and i not in R:R[i]=s.cancel(m/S[j])
   if i in R and j in S and s.cancel(m/R[i]/S[j])!=1:conflicts.append((i,j))
assert len(R)==10 and len(S)==10 and not conflicts;print('positive diagonal gauge (rows/columns):',R,S)
q=s.zeros(10);
for i,r in enumerate(M):
 for j,v in r.items():q[i,j]=v.subs(zero)
assert q.rank()==7; z=s.Matrix([7,5,2,1,3,5,1,1,1,1]);assert q*z==s.zeros(10,1);print('constant rank 7, positive kernel',list(z))

Sps=s.symbols('v3 v5 v6 v7 v9 v10 v11 v12 v13 v14');H=(A,B,C,D,E)
for label,flip in [('physically-corrected',False),('printed',True)]:
 M0=matrix(b,b);L=[]
 for i,row in enumerate(M0):
  val=sum(a.subs(d,b)*Sps[j]for j,a in row.items())*(-1 if i in (2,8) else 1)
  L.append({j:s.diff(val,v) for j,v in enumerate(H) if s.diff(val,v)!=0})
 if flip:L[7][4]*=-1
 for I in ('01579','45679','03579','01589','14589','23468'):print(label,I,minor(L,[int(t)for t in I],list(range(5))))
