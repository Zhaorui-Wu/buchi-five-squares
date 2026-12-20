"""All bounds use integer arithmetic. Run with assertions enabled."""
from functools import lru_cache
from math import comb

U = 3 * 10**10

def ceildiv(a, b):
    return -((-a)//b)

def certify(n=18, q100=2550, L100=1021, shift=45, contact=800514):
    """Pairs volume at n=18, using the smallest permissible A."""
    assert (n,q100,L100,shift,contact) == (18,2550,1021,45,800514)
    q,L,s = [i*U//100 for i in (q100,L100,0)]
    C,b,m = 2*q, q*contact//1000000, 2*n-1
    assert b*10**6==q*contact and 100*q==U*q100 and 100*L==U*L100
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
    # The signed integrand is >= -5 C^2 everywhere.
    assert gap*10**5 > B
    assert 5*C*C <= 14000*U**2
    # A Lipschitz bound suffices. The five D_2 terms have coefficient 7/2.
    assert 2*(2*C+5*(C+L)+20*L)+35*(C-2*L) <= 2800*U
    # Volume excess <= 2 eta, eta=5 n q/(2 A), and volume ratio < 2.
    assert 5*n*q*10**10 < 2*U*A
    assert 5*q*10**12 < 4*U*A
    assert 200*(C+U)*q*10**10 < U**2*A*5**(n-1)
    error=ceildiv(B*(14000*2*100+2800*2+100),10**12)
    assert (gap-error)*10**6>7*B
    print("certified margin after all rounding costs > 7e-6")


def elimination():
    from fractions import Fraction as F
    from math import factorial, ceil
    R=1<<1104
    Amin=1<<45
    Amax=1<<300
    g=F(337255,10**5)
    assert 2+F(70,51)+F(2,Amin)<g
    assert 5*F(1021,100) >= 2*F(51,2)
    d0=F(1,1<<40)
    d1=F(24965,10**9)
    dm=F(734,10**9)
    # 68 initial ceilings, 1 final ceiling, 1 derivative ceiling,
    # 2 extraction, 1 discrepancy, and b <= .8 A+2.
    assert 20*(68*d0+d1+dm+F(73,Amin))+F(2,Amin)<F(514,10**6)
    e0,e1=ceil(g/d0),ceil(g/d1)
    assert (e0,e1)==(3708157940256,135092)
    assert factorial(33)*e0**34 < R**2
    coeff=56*g*factorial(34)*e1**34+1
    assert coeff*Amax<R
    D=int(coeff/dm)
    assert D==(56*337255*10**4*factorial(34)*135092**34+10**9)//734
    assert D.bit_length()==736
    print("initial e, final e, uniform radical degree bits",e0,e1,D.bit_length())
    return D


def threshold(D):
    """The three-step criterion, with the same radius convention as components.md."""
    from math import isqrt
    a,s,n=44+(2*D+1)*(2*D+2),3,18
    b0=max(20,(2*D-1).bit_length())
    assert b0==737
    logk=40*(1104+(b0<<422))
    c=(4*s+2)*(2*s+3)*a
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
    assert top==1963
    assert (1<<top)>max(lf+2,(b0<<426)+2)
    print("three-step threshold T3 argument",top)


if __name__=="__main__":
    assert __debug__
    certify()
    threshold(elimination())
