"""Check inequalities in lift.md. Python 3.10+, assertions enabled. No search."""
from fractions import Fraction as F
from math import isqrt, factorial, lcm, ceil, prod, comb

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

def threshold(D):
    labels=44+(2*D+1)*(2*D+2)
    s=3
    radius=(2*D-1).bit_length()
    logk=40*(1104+(radius<<422))
    c=(4*s+2)*(2*s+3)*labels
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
    assert (1<<top)>max(lf+2,(radius<<426)+2)
    print("D bits",D.bit_length(),"radius exponent",radius,"T3 argument",top)
    return top

def check(tau, energy_fraction):
    w=[1+tau*j for j in range(1,18)]
    d0=ceil((2+tau*energy_fraction*F(70,51))*A)
    l=lcm(*w)
    g=l*(d0//l+1)
    assert d0<g and all(g%wi==0 and g>wi*slope for wi in w)
    contraction=39*ceil(d0*factorial(17)*F(g,r)**17/prod(w))
    assert contraction<R
    D=d0*factorial(18)*g**17//(prod(w)*slope**18)
    assert 1<D<R
    print("tau",tau,"first contraction bits",contraction.bit_length(),"D",D)
    return threshold(D)

base=check(21,F(1))
tilted=check(26,F(89,100))

assert (base,tilted)==(930,924)
