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

from fractions import Fraction as F
from math import lcm, ceil, prod, comb

assert __debug__
n = 18
A = 2**200
R = 2**1104
P0 = ceil(F(A, 2**40))
a = 4281*A//10**7
b = 800514*A//10**6-20
assert 5*b-4*A-6*a >= 20
assert 5*n*a<A and 9*n*a<2*A
assert 68*P0+ceil(F(24965*A,10**9))+3<=a
assert 56*ceil(F(172*A,51))*factorial(34)*135092**34+A<R//2
assert factorial(16)*3708157940256**17<R**2

r = ceil(F(A,2**32))
a1 = a-r-40
slope = a1-34*P0
assert slope>r>0
assert 19*100*R*factorial(16)*(100*R+1)**16<R**18
assert 22*100*R*factorial(17)*(100*R+1)**17+R<R**19

assert F(43*51,70*A)<F(1,10**10)
assert (1+F(1,10**10))**34<F(101,100)
assert F(89,100) > F(889,1000)*(1+F(1,10**10))
tail=sum(comb(34,j)*F(889,1000)**j*F(111,1000)**(34-j) for j in range(17))
assert tail < F(25,10**10)
assert F(101,100)*tail*1400 < F(7,10**6)


assert factorial(33)*3708157940256**34<R**2
assert F(2042,2550)>=F(800514,10**6)
assert (1<<50)*A<R//4
def threshold(labels, depth, n, logk):
    U=upper(labels,depth,logk,n)
    print("labels",labels,"U+2",U+2,"T3",(U+2).bit_length())
    return (U+2).bit_length()
assert upper(64,2,3327,17)+2==831012202816523300626
print("conditional comparison")
threshold(42,2,17,2211)
threshold(47,2,17,3325)
threshold(22,2,17,2211)
threshold(22,2,17,3325)
threshold(20,2,17,2214)
assert (5*R+1)*(R+2)+2*R**2+2*R<8*R**2
assert (5*R+1)*(R+2)+R<8*R**2
assert 2*(5*R+1)<16*R and 64*R<8*R**2
assert (80001*(1<<28))//10**5-19*103>=800001*(1<<28)//10**6
assert (12*R+3)*(R**2+R)<2**12*(R+1)**3
assert R**2+4*R+4<8*R**2
def report(D,extra=0):
    assert 1<D<R
    radius=max(20,(16*D-1).bit_length())
    print("D",D, "bits",D.bit_length(), "log2 B",radius)
    assert 1<<radius>=16*D
    labels=44+2*(2*D+1)+extra
    logk=(radius<<422)+100*1104
    t=threshold(labels,3,18,logk)
    assert (1<<t)>(radius<<426)+2
    return t
def lifted(rate):
    tau=26
    w=[1+tau*j for j in range(1,18)]
    d0=ceil((2+tau*F(89,100)*F(70,51))*A)
    l=lcm(*w)
    g=l*(d0//l+1)
    reserve=ceil(F(A,2**32))
    a1=rate*(a-reserve-40)
    slope=a1-rate*34*P0
    assert slope>reserve and a1+reserve+rate*38<=rate*a
    assert d0<g and all(g%wi==0 and g>wi*slope for wi in w)
    contraction=39*ceil(d0*factorial(17)*F(g,reserve)**17/prod(w))
    assert contraction<R
    D=rate*d0*factorial(18)*g**17//(prod(w)*slope**18)
    return report(D,25 if rate==3 else 0)
Dold=(56*337255*10**4*factorial(17)*135092**17+10**9)//734
print("previous eliminator with shifted modulus")
told=report(Dold)
print("logarithmic shift and generic lift")
tlog=lifted(1)
print("nilpotent flow and generic lift")
tflow=lifted(3)

assert (told,tlog,tflow)==(852,702,675)
assert upper(47,2,3325,17)+2==609909894309103729234
assert upper(42,2,2211,17)+2==363436199662476299410
assert upper(22,2,2211,17)+2==190371628844301179410
assert upper(20,2,2214,17)+2==173298129461074050178
assert upper(22,2,3325,17)+2==285490419767387021234
# stand-alone projection in flow.md
Delta=1215*A//10**6
mu=23*A//10**6
assert 6*(34*P0+1+mu+36)+2*Delta<=6*a
ws=[1+21*j for j in range(1,18)]
d0=ceil(A*(2+21*F(70,51)))
ll=lcm(*ws)
g=(d0//ll+1)*ll
assert g>d0 and all(g%w==0 and g>w*Delta for w in ws)
e=39*ceil(d0*factorial(17)*F(g,Delta)**17/prod(ws))
assert (e.bit_length(),(e//(mu+1)).bit_length())==(385,200)
# Exact conic exceptional offsets. These are indices of the five marked lines.
for i in range(5):
    row=[]
    for j in range(5):
        if i==j:continue
        x,y,z=[t-i for t in range(5) if t!=i and t!=j]
        value=(x*y+x*z+y*z)**2-4*(x+y+z-(j-i))*x*y*z
        assert 0<abs(value)<=92
        row.append(value)
    print("conic",i,row)
print("all combined arithmetic checks passed")
