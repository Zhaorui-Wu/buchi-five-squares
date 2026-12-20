"""Only the explicit four-term map on the physical five-square problem. Global positive controls, exact divisibility, and local prime stress tests. Pure Python."""
from math import gcd,prod
from functools import reduce
from collections import Counter
# Ascending polynomial arithmetic for this fixed integer.
def add(a,b):return [sum((a[i] if i<len(a) else 0,b[i] if i<len(b) else 0)) for i in range(max(len(a),len(b)))]
def mul(a,b):
 c=[0]*(len(a)+len(b)-1)
 for i,u in enumerate(a):
  for j,v in enumerate(b):c[i+j]+=u*v
 return c
def powpoly(a,n):return reduce(mul,[a]*n,[1])
def val(c,t):
 v=0
 for a in reversed(c):v=v*t+a
 return v
def divmon(c,h):
 r=c[:];out=[0]*(len(c)-len(h)+1)
 for i in reversed(range(len(out))):
  out[i]=r[i+len(h)-1]
  for j,a in enumerate(h):r[i+j]-=a*out[i]
 assert not any(r);return out
Z=8**8;A=[1,1];B=[4,1];U=[2,-1];V=[2,1]
B0=mul(powpoly(A,2),powpoly(mul(U,B),8));B1=add([Z],[-a for a in B0])
K0=divmon(B1,mul([0,0,1],powpoly(V,2)));K=reduce(mul,[A,B,[-4,0,1],K0]);assert len(K)==19
print('Q ascending:',K0,'degree(K)',len(K)-1)
def forms(s,z):
 a=s+1;b=s+4;g=s*s-4;t=a*a*((2-s)*b)**8;lines=(b-2*z,a-z,s,a+z,b+2*z)
 F=[3*g*z*z*t,3*g*z*z*(Z-t),Z*a*a*lines[0]*lines[4],-Z*b*b*lines[1]*lines[3]]
 assert sum(F)==0
 return lines,F
def supported(f,m):
 while abs(f)>1:
  g=gcd(f,m)
  if g==1:return False
  f//=g
 return True
counts=Counter()
for t in sorted(set(range(3,2052))|{2**k for k in (13,21,37,62)}|{3**k for k in (9,16,36)}):
 s=t*t;z=2*t;y=tuple(range(t-2,t+3));ls,f=forms(s,z);assert tuple(i*i for i in y)==ls
 g=reduce(gcd,f);pr=[i//g for i in f];m=6*Z*prod(y)*z*abs(val(K,s))
 assert m%g==0 and supported(prod(pr),m//g)
 assert (Z*(s+1)*(s+4)*y[0]*y[1]*y[3]*y[4])%g==0
 counts['actual']+=1
print('exact all-prime conductor divisibility on physical positive consecutive controls:',counts['actual'])
def order(x,p):
 assert x
 n=0
 while x%p==0:x//=p;n+=1
 return n,x
def local(p,h):
 M=p**h; const=order(6*Z,p)[0]
 def check(s,z):
  if not z or s in (-4,-2,-1,0,2):return None
  ls,f=forms(s,z);kv=val(K,s)
  if 0 in ls or 0 in f or not kv:return None
  wry=[order(x,p) for x in ls]
  if any(v%2 or (u%8!=1 if p==2 else pow(u%p,(p-1)//2,p)!=1)for v,u in wry):return None
  vf=[order(x,p)[0] for x in f];g=min(vf);bit=int(max(vf)>g)
  raw=sum(v//2 for v,u in wry)+order(z,p)[0]+order(kv,p)[0]
  assert g+bit<=raw+const
  a=order(s+1,p)[0];b=order(s+4,p)[0];wo=order(Z,p)[0]
  assert g<=wo+a+b+sum(wry[i][0]//2 for i in (0,1,3,4))
  return g,bit,raw+const-g-bit
 good=base=0;maximum=0;tight=None;extra=0
 for s in range(1,M+1):
  for z in range(1,M+1):
   r=check(s,z)
   if r is not None:
    good+=1;G,B,m=r;base+=(G>0);maximum=max(maximum,G);tight=m if tight is None else min(tight,m)
 for k in (1,2,3,5,8,13,21):
  for t in (-4,-2,-1,0,2):
   for a in range(1,7):
    for j in (0, max(0,k-1),k,k+1):
     for c in (1,2,3):
      r=check(t+a*p**k,c*p**j)
      if r is not None:
       extra+=1;G,B,m=r;base+=(G>0);maximum=max(maximum,G);tight=m if tight is None else min(tight,m)
 print('p',p,'mod',M,'concrete integer representatives',M*M,'admitted local grid controls',good,'additional admitted collision trials',extra,'positive content controls incl repeats',base,'max vG',maximum,'minimum local divisibility slack',tight)
for p,h in ((2,7),(3,4),(5,3),(7,2),(11,2),(13,2)):local(p,h)
print('PASS; local grids are illustrative controls, completeness comes from the all-prime proof')

