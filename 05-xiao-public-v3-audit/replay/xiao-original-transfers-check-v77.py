from fractions import Fraction as F
from itertools import combinations,product
from math import prod
pairs=list(combinations(range(5),2))
def phys(A,w):
 y=[F(a,w) for a in A];m=(y[1]**2-y[0]**2-1)/2; x=[(m+i+Y)/2 for i,Y in enumerate(y)]; n=x[0]*(m-x[0]);assert all(X*(m+i-X)==n for i,X in enumerate(x));return x,n
def menus():
 for b,B,c,d,D,g in product((1,2),(1,2),(1,2),(1,3),(1,3),(1,2,4)):
  q={(i,j):F(1) for i,j in pairs}
  q.update({(0,2):b,(1,3):B,(2,4):c,(0,3):3//d,(1,4):3//D,(0,4):4//g})
  yield (b,B,c,d,D,g),q
def cells(x,N,q,free):
 target={0:N}; target.update({1<<i:X for i,X in enumerate(x)});target.update({(1<<i)+(1<<j):(x[j]-x[i])/q[i,j] for i,j in pairs})
 L={a:free for a in range(32) if a.bit_count()>=3}
 for a in sorted(target,key=int.bit_count,reverse=True): L[a]=target[a]/prod(L[v] for v in L if v&a==a)
 # s indexed by ONE rather than zero bits in the natural notation
 return [L[31-w] for w in range(32)]
def bilinear(h):
 b,B,c,d,D,g=map(F,h)
 return [(4,{0:d,1:-b*2/B,2:1}),(4,{3:d,1:1,2:-B*2/b}),
 (0,{1:D,3:1,2:-B*2/c}),(0,{4:D,3:-c*2/B,2:1}),
 (3,{0:g,1:-b*D,2:2/c}),(3,{4:g,1:c,2:-(3/D)*2/b}),
 (1,{0:g,3:c,2:-(3/d)*2/b}),(1,{4:g,3:-b*d,2:2/c}),
 (2,{0:B*g,1:-D*3/d,3:1}),(2,{4:B*g,1:1,3:-d*3/D})]
def scr(q,i,j):return F(q[tuple(sorted([i,j]))])
def standard(q,l):
 I=[i for i in range(5) if i!=l];return {i:F((-1)**pos,prod(scr(q,i,k) for k in I if i!=k)) for pos,i in enumerate(I)}
def inspect():
 x,N=phys([11,50,71,88,103],9)
 out=[0]*10;full=0; broken=set()
 for h,q in menus():
  s=cells(x,N,q,F(1));t=[s[a]*s[31-a] for a in range(32)]
  for i,j in pairs:
   V,W,U,J=(prod(s[k] for k in range(32) if ((k>>i)&1,(k>>j)&1)==(a,b)) for a,b in [(0,0),(1,1),(0,1),(1,0)])
   assert x[i]==V*U and x[j]==V*J and V-W==(j-i)/q[i,j] and J-U==q[i,j]
  chk=[]
  for r,(l,cs) in enumerate(bilinear(h)):
   base=standard(q,l);I=list(base);P={i:t[1<<i]*t[(1<<i)+(1<<l)] for i in I}
   assert sum(base[i]*P[i] for i in I)==sum(i*base[i]*P[i] for i in I)==0
   raw=[cs.get(i,0)/base[i] for i in I]
   ok=all((raw[j]-raw[0])*(I[1]-I[0])==(raw[1]-raw[0])*(I[j]-I[0]) for j in (2,3))
   val=sum(cs.get(i,0)*P[i] for i in I)
   assert ok==(val==0)
   chk.append(ok);out[r]+=ok
  if all(chk):full+=1
  broken.add((h[0]==h[2],tuple(i+1 for i,b in enumerate(chk) if not b)))
 print('printed 7.1 valid per row:',out,'all ten',full,'broken conditional rows',broken)

def rank(A):
 a=[list(map(F,row)) for row in A];n=len(a);k=0
 for j in range(len(a[0])):
  z=next((r for r in range(k,n) if a[r][j]),None)
  if z is None:continue
  a[k],a[z]=a[z],a[k]
  for r in range(k+1,n):
   t=a[r][j]/a[k][j]
   if t:a[r]=[bb-t*aa for aa,bb in zip(a[k],a[r])]
  k+=1
  if k==n:break
 return k
def ranks(h,q,s):
 t=[s[a]*s[31-a] for a in range(32)]; MS=[];MH=[]
 for l in range(5):
  bs=standard(q,l)
  for k in [0,1]:
   MH.append([bs[i]*i**k*t[(1<<i)+(1<<l)] if i in bs else F() for i in range(5)])
   MS.append([bs[i if j==l else j]*(i if j==l else j)**k*t[1<<(i if j==l else j)] if l in (i,j) else F() for i,j in pairs])
 assert rank(MH)==4 and rank(MS)==7
 return (4,7)
def checked_true(x,N,q,s):
 assert all(a>0 for a in s)
 assert prod(s)==N
 for i in range(5):
  assert prod(s[w] for w in range(32) if not w&(1<<i))==x[i]
  assert prod(s[w] for w in range(32) if w&(1<<i))==N/x[i]
 for i,j in pairs:
  V,W,U,J=(prod(s[k] for k in range(32) if ((k>>i)&1,(k>>j)&1)==(a,b)) for a,b in [(0,0),(1,1),(0,1),(1,0)])
  assert x[i]==V*U and x[j]==V*J and x[i]*N/x[i]==V*W*U*J
  assert V-W==F(j-i)/q[i,j] and J-U==q[i,j]
def check_pub(h,q,s):
 t=[s[a]*s[31-a] for a in range(32)]
 b,B,c,d,D,g=map(F,h); rawres=[]; fixedres=[]
 for r,(l,cs) in enumerate(bilinear(h)):
  I=[i for i in range(5) if i!=l];P={i:t[1<<i]*t[(1<<i)+(1<<l)] for i in I}
  aa=standard(q,l)
  assert sum(aa[i]*P[i] for i in I)==sum(i*aa[i]*P[i] for i in I)==0
  val=sum(v*P[i] for i,v in cs.items());rawres.append(val)
  if r==6:cs={0:g,3:b,2:-(3/d)*2/c}
  if r==7:cs={4:g,3:-c*d,2:2/b}
  vv=sum(v*P[i] for i,v in cs.items());assert vv==0;fixedres.append(vv)
 assert (not any(rawres))==(b==c)
 if b!=c:assert [i+1 for i,x in enumerate(rawres) if x]==[7,8]
 return rawres
def compact_example():
 poly=((-8,4,2,11,-2,1),(-4,4,-11,-1,-1,1),(0,12,0,5,0,-1),(4,4,11,-1,1,1),(8,4,-2,11,2,1),(-4,0,5,0,3))
 Q=2**160
 lo,hi=0,Q
 while hi-lo>1:
  mid=(lo+hi)//2
  if 3*mid**4+5*mid**2*Q**2-4*Q**4>0:hi=mid
  else:lo=mid
 u=F(lo,Q); z=[sum(v*u**i for i,v in enumerate(r)) for r in poly];Y=[abs(a/z[-1]) for a in z[:5]]
 assert all(Y[i]**2-2*Y[i+1]**2+Y[i+2]**2==2 for i in range(3)) and min(Y)>1
 x,N=phys(Y,1);H=max(Y)
 K=1<<((H.numerator.bit_length()-H.denominator.bit_length())//8)
 return u,Y,x,N,H,K
def local_pattern(p,n=16):
 v=lambda a:0 if a%p else 1+v(a//p)
 # near P_i is True, near 0 is False; distinct places are intentionally independent
 low=({0,1,2,3} if p==2 else {0,1,2} if p==3 else set(range(5)))
 vs=[v(i) for i in range(1,6)]; e=[z if i in low else n-z for i,z in enumerate(vs)]
 weights=[0]*32
 for r in range(1,n+1):
  a=sum(1<<i for i,u in enumerate(e) if u<r);weights[a]+=1
 assert sum(weights)==n and all(sum(b for a,b in enumerate(weights) if not a&(1<<i))==e[i] for i in range(5))
 h,q=next((h,q) for h,q in menus() if h==(2,1,1,3,3,4))
 for i,j in pairs:
  extra=v(j-i)-min(vs[i],vs[j]) if (i in low)==(j in low) else 0
  assert extra==v(int(q[i,j]))
  assert sum(b for a,b in enumerate(weights) if not a&((1<<i)|(1<<j)))==min(e[i],e[j])
 return {str(a):b for a,b in enumerate(weights) if b}
def main():
 import sys,json
 inspect()
 xx,nn=phys([11,50,71,88,103],9)
 u,Y,x,N,H,K=compact_example()
 h0=(2,1,1,3,3,4);selected={}
 for h,q in menus():
  s=cells(xx,nn,q,F(1));checked_true(xx,nn,q,s);r=check_pub(h,q,s);ranks(h,q,s)
  ss=cells(x,N,q,F(K));checked_true(x,N,q,ss);check_pub(h,q,ss)
  assert min(ss)>1
  if h==h0:
   selected={'menu':h0,'small':{'y':[str(F(z,9)) for z in [11,50,71,88,103]],'x':list(map(str,xx)),'N':str(nn),'s':list(map(str,s)),'printed_row_residuals':list(map(str,r))},'large':{'u':str(u),'Y':list(map(str,Y)),'x':list(map(str,x)),'N':str(N),'K':K,'s':list(map(str,ss))}}
   assert any(y.denominator>1 for y in Y) and all(y.denominator>1 for y in Y)
 print('96/96 small all ten normalized transfers; corrected 10x5,10x10 ranks 4,7 on all 96')
 print('96/96 large compact rational windows (one common physical window, distinct menus): min of every atom exceeds one; free K',K,'H range [2^%s,2^%s)'%(H.numerator.bit_length()-H.denominator.bit_length()-1,H.numerator.bit_length()-H.denominator.bit_length()+1))
 for p in [2,3,5,7]:print('local nested multiplicities, order 16, p=',p,local_pattern(p))
 if '--controls' in sys.argv: print('LITERAL_CONTROLS='+json.dumps(selected,separators=(',',':')))
if __name__=='__main__':main()
