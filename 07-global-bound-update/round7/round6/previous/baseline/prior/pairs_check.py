"""All bounds use integer arithmetic. Run with assertions enabled."""
from functools import lru_cache
from math import comb
assert __debug__, "run with assertions enabled"

U = 3 * 10**10

def ceildiv(a, b):
    return -((-a)//b)

def certify(n, q100, L100, shift, contact=80001):
    q,L,s = [i*U//100 for i in (q100,L100,0)]
    C,b,m = 2*q, q*contact//100000, 2*n-1
    A=2**shift
    assert L<b<=2*L and 2*L<C and b<C-L
    norm=m*U
    B=norm**(m-1)

    @lru_cache(None)
    def power(t):
        # B times (t_+ / norm)^(m-1), exactly.
        assert t<=norm
        r=max(t,0)**(m-1)
        return r,r

    def first(a,b):
        u,v=power(a)
        if a==b:
            f=(m+1)*max(0,a)
            return f*u,f*v
        w,z=power(b)
        return ((b*b*w-a*a*v)//(b-a),ceildiv(b*b*z-a*a*u,b-a))

    def triangle(det,t0,t1,t2):
        a,b,c=sorted((t0,t1,t2))
        if a==c:
            x,y=power(a)
            return det*x//(2*U**2), ceildiv(det*y,2*U**2)
        l,r=first(a,b)
        v,w=first(b,c)
        d=(c-a)*m*(m+1)*U**2
        return (det*(v-r))//d,ceildiv(det*(w-l),d)

    weights=[comb(n-1,i) for i in range(n)]
    def bounds(fun, marg=False):
        # Full inclusion-exclusion.
        lo=hi=0
        for i in range(1 if marg else n):
            for j in range(n):
                l,h=fun(i,j)
                z=weights[i]*weights[j]
                if (i+j)%2:
                    lo-=z*h
                    hi-=z*l
                else:
                    lo+=z*l
                    hi+=z*h
        return lo,hi

    def integral(vertices,transform=lambda x,y:(x,y),marg=False):
        # Triangulate convex polygon from first vertex.
        x0,y0=vertices[0]
        triangles=[]
        for j in range(1,len(vertices)-1):
            x,y=vertices[j]
            r,t=vertices[j+1]
            triangles.append((abs((x-x0)*(t-y0)-(y-y0)*(r-x0)),j))
        points=[transform(x,y) for x,y in vertices]
        assert all(y>=s and (marg or x>=s) for x,y in points)
        def term(i,j):
            v=[norm-i*x-j*y for x,y in points]
            lo=hi=0
            for det,k in triangles:
                l,h=triangle(det,v[0],v[k],v[k+1])
                lo+=l
                hi+=h
            return lo,hi
        return bounds(term,marg)

    dim,_=integral([(s,s),(C-s,s),(s,C-s)])
    _,low=integral([(s,s),(L,s),(L,C-L),(s,C-s)])
    sq,_=integral([(s,s),(L,s),(L,L),(s,L)])
    saving=10*sq
    for i in (2,3,4):
        z=((i+1)*L-C)//(i-1)
        r=0
        if z>s:
            _,r=integral([(s,s),(L,s),(L,z),(s,z)])
        saving-=(i-1)*r
    large=0
    pts=[0,2*L-b,L,b,C-L]
    for i in range(5):
        for y,z,j in zip(pts,pts[1:],(-6,i-6,2-i,2)):
            if y==z or j==0:
                continue
            def roof(v):
                return C-max(v,4*L-3*v)-i*max(0,v+b-2*max(v,L))//2
            u,v=roof(y),roof(z)
            assert 2*(u-v)==j*(z-y)
            if max(u,v)<=L:
                continue
            if min(u,v)<L:
                assert 2*(u-L)%j==0
                w=y+2*(u-L)//j
                if u<L:
                    y,u=w,L
                else:
                    z,v=w,L
            poly=[(L,y),(u,y),(v,z),(L,z)]
            def transform(t,w):
                return 2*t-b,w
            ml,mh=integral(poly,transform,True)
            jl,jh=integral(poly,transform)
            large+=ceildiv(j*(mh-jl if j>0 else ml-jh),2)
    gap=dim-5*low-large+saving
    print("n, q*100, L*100, log2(A)",n,q100,L100,shift)
    for name,x in [("dimension",dim),("first",low),
                   ("second",large),("saving",saving),("gap",gap)]:
        print(name,x/ B)
    assert n==17 and q100==2600 and L100==1041 and contact==80001 and shift==28
    # Check the signed integrand on the half-unit grid in [0,34]^2.
    def g(t):
        return max(0,t)**2  # twice the area, in scaled units
    def grid(x,y):
        d0=g(C-x-y)
        d1=max(0,d0-g(C-L-y))
        h=max(y,4*L-3*y)
        a=max(0,(y+b)//2-max(y,L))
        s=2*max(0,L-x)*sum(min(i*max(0,L-y),max(0,C-L-y)) for i in range(1,5))
        d2=sum(max(0,g(C-L-h-i*a)-g(C-(x+b)//2-h-i*a)) for i in range(5))
        return d0-5*d1+s-d2
    assert min(grid(i*U//2,j*U//2) for i in range(69) for j in range(69)) > -1100*2*U**2
    # Signed volume loss, change between anchor and cell, lattice rounding.
    assert 5*n*q*10**7 < 42*2*A*U
    assert 5*q*10**8 < 13*4*A*U
    assert 200*(C+U)*q*10**8 < U**2*A*5**(n-1)
    correction=ceildiv(B*(1400*43*10+1200*13+1),10**8)
    print("margin with corrections",(gap-correction)/B)
    return (gap-correction)*1000>3*B

if __name__=="__main__":
    assert certify(17,2600,1041,28)
