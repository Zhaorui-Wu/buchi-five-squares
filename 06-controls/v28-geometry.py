"""Exact independent geometry check for Pell v28. SymPy; no numerical extrapolation."""
import sympy as S
from itertools import product
s,z,w,v=S.symbols("s z w v")
a,d,g=s+1,s+4,s**2-4
C=8**8
b0=a**2*((2-s)*d)**8; b1=C-b0
F=[3*g*z**2*b0,3*g*z**2*b1,C*a**2*(d**2-4*z**2),-C*d**2*(a**2-z**2)]
I=S.factor(F[0]+F[1]); assert S.expand(sum(F))==0
u=S.cancel(F[0]/I); v0=S.cancel(F[2]/I)
assert S.degree(u,s)==18
assert S.simplify(S.diff(v0,z)+2*a**2*d**2/(3*g*z**3))==0
assert S.simplify(z**2-a**2*d**2/(3*g*v0+4*a**2))==0
assert S.degree(3*g*v+4*a**2,v)==1
D=max(S.Poly(f,s,z).total_degree() for f in F); assert D==22
tops=[S.expand(sum(c*s**i*z**j*w**(D-i-j) for (i,j),c in S.Poly(f,s,z).terms())).subs(w,0) for f in F]
assert all(S.expand(i-j)==0 for i,j in zip(tops,[3*s**20*z**2,-3*s**20*z**2,0,0]))
p0=tuple(S.solve(F[2].subs(z,0),s))
assert set(p0)=={-4,-1}
base=set((n,0) for n in p0)
for n in S.solve(g,s):
 for rr in S.solve(F[2].subs(s,n),z):
  assert all(S.expand(f.subs({s:n,z:rr}))==0 for f in F);base.add((n,rr))
assert tuple(sorted(base))==((-4,0),(-2,-1),(-2,1),(-1,0),(2,-3),(2,3))
# Independent sign-line Gram for exactly the two weights used in the terminal.
V=list(product((-1,1),repeat=5))
M=S.Matrix([[(-2 if x==y else int(sum(t!=v for t,v in zip(x,y)) in (1,5))) for y in V] for x in V])
from math import prod
U=[S.Matrix([prod(s[i] for i in I) for s in V]) for I in ((0,1,2,4),(0,2,3,4),(1,3),())]
for q,k in zip(U,(-4,-4,0,4)): assert M*q==k*q
print("Coordinate degree:",D,"base-plane field degree: 18 x 2 = 36")
print("Affine base points:",sorted(base))
print("Highest terms:",tops)
print("Quartic boundary characters, their product and constant: -4,-4,0,4")
