"""Exact arithmetic for main.md and conditional.md. No integer window search."""
from math import factorial, isqrt
assert __debug__
n=17
r=1104
R=1<<r
def upper(a,s,logk,n=17):
    # d,c,v exact. Remaining uppercase names represent binary-log bounds.
    c=(4*s+2)*(2*s+3)*a
    d=c*n
    v=2*isqrt((6*d).bit_length())+3
    Z=12+8*logk
    U=((4*s+14)*d+10*(s+2))*Z
    E0=(4*s+12)*Z
    W=2+c*(n.bit_length()+1)*n*n*v*v+d*((128*n**3*v**2*d**4).bit_length()+4*E0)
    M=U+1+2*W
    L=(200*(7+3*M)+200*n*n)*530*(84*n+94+max(2000,n))
    return 2*(14+8*logk+L+2+U)


B=1<<190
D=1500817361548655254536905144482021033383991463864258455627
assert D<B
assert upper(4,2,16,2)+2 == 21404094458165090
assert sum(168-a for a in range(129)) == 13416
assert sum(max(0,(128-a+1)//2) for a in range(129))*3<13416
assert 129*168+32768<1<<16
for i in range(5):
    a,b,c,d=[j-i for j in range(5) if j!=i]
    for x,y in [(a*b,c*d),(a*c,b*d),(a*d,b*c)]:
        if x==y: assert i==2 and abs(x)==2
u2=upper(20,2,2214,17)+2
ug=upper(20,2,4422,17)+2
assert u2==173298129461074050178
assert ug==344689076637261559426
assert upper(42,2,4419,17)+2==723355447774846203538
assert 7*R**2+14*R+2<8*R**2
assert 2*R**2+2*R+(2*R**3+R+1)*(R+2)+(R+1)*R<8*R**4
print("two-step directional hypotheses",u2,ug)
logk=700*1104
k=1<<logk
tsmall=upper(67,5,logk,18)+2
t=tsmall+10**7
print("five-step necessary condition",tsmall,"plus",10**7,"=",t)
assert t==1418269632430524384045170
assert t>7*440000 and t>1104*1000+1
assert 100**3<2**20 and 230000*20+6<3*(2*logk)
assert 7*280000+3*1104+20<10**7
assert R**604<k//4
assert 3*R**600+4*R**602<k//2
assert 2*R**200+100<R**201
assert R**201*R**3+R**602<2*R**602
assert 3*R**200<k
assert R**602>R**600+R*(R+1)+R+2
assert R**15>2*R*(R**8+4*R)
assert R**100>5*R**91+2*R+1 and 2*R**92<R**94
assert (10*R**190)<R**300
for z in (32,100,B):
    assert 7*z*z+9*z+12<8*z*z and 23*z<=z*z
    assert 100*(4*z*z+4)<=z**4 and 576*z**7<=z**9
    assert 24*z*(z+1)*(2*z*z+1)*z*(3*z*z+1)<=576*z**7
    assert 3*2*z*z*(5*z*z//4+1)<z**5
    assert 5*20+(45*5+24)*z*z<13*20*z*z
    assert 4**5<=z**2 and 3*z<=z**2
    assert 4*z*z*(3*z*z+1)*z**4+z**4+z**3<z**10
assert 4**10<=B and 28*B*B+5 < 2**421
assert 44*B*B<2**422
biglog=11*190*B*B
assert biglog==2090<<380 and biglog>logk
x=upper(67,5,biglog,18)+2
print("full-list ceiling plus two",x)
print("three-layer candidate",x.bit_length())
assert x.bit_length()==452
assert (1<<452)-1>190<<422
assert x < (1<<452)-100
print("round 7 integer checks passed")
