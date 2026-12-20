# Only the four explicit v28 forms for the ordinary integer Buchi five-window are checked.
import sympy as v
from math import prod
x,y,z=v.symbols('x y z')
Q=[(1-i)*x*x+i*y*y+i*(i-1) for i in range(5)]
s=Q[2]; Z=y*y-x*x+3; a=s+1; d=s+4; g=s*s-4; C=8**8
b0=a**2*((2-s)*d)**8
F=[3*g*Z**2*b0,3*g*Z**2*(C-b0),C*a*a*Q[0]*Q[4],-C*d*d*Q[1]*Q[3]]
f=list(map(lambda w:v.Poly(w,x,y),F));assert sum(f).is_zero
for i,w in enumerate(f):
    degree=int(w.total_degree()); n=sum(abs(int(c)) for c in w.coeffs())
    print(i+1,degree,n,n.bit_length())
    assert degree<=44 and n<=2**70
for eqn,term in [(z-x*y*(1+x+y),x*y*(1+x+y)),(x**3*z-y*(1+x+y),y*(1+x+y)/x**3),(y**3*z-x*(1+x+y),x*(1+x+y)/y**3)]:
    assert v.cancel(eqn.subs(z,term))==0
    t=v.Poly(eqn,x,y,z); assert t.total_degree()<=4 and sum(abs(c) for c in t.coeffs())<=16
assert 2*10**15*6**5+4<10**16*5**5
assert 6*8**8*2**13<=2**40
assert 2**8*2**40*9*16<=2**56
print("plane atlas g=4; original image raw-coordinate degrees/coefficient bounds PASS")
