"""All bounds use integer arithmetic. Run with assertions enabled."""
from functools import lru_cache
from math import comb

U = 3 * 10**10

def ceildiv(a, b):
    return -((-a)//b)

def certify(n=22, q100=2700, L100=1083, shift=200, contact=801880):
    """Pairs volume at n=22 using the integration routine of amp_check.py."""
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
    return F(gap,B)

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
from math import lcm,ceil,prod
A=2**200
R=2**2048
gap=certify()
assert gap>F(27,10000)
assert F(1083,100)<27*F(801880,10**6)<=2*F(1083,100)
assert 2*F(1083,100)<54 and 27*F(801880,10**6)<54-F(1083,100)
eta=F(5*22*27,2*A)
assert eta<F(1,10**50) and 5*54**2<15000
assert 2*54+5*(54+11)+20*11+F(35,2)*(54-21)<1500
assert 15000*2*eta+1500*F(5*27,2*A)+F(200*55*27,A*5**21)<F(1,10**40)
T=F(8239,10000)
assert T*(43+eta)<43*F(824,1000)
beta=sum(comb(42,j)*T**j*(1-T)**(42-j) for j in range(22))
assert F(101,100)*1460*beta<F(26,10000)
print("floor(1e9 * gap), ceil(1e9 * discarded upper bound)",int(gap*10**9),ceil(F(101,100)*1460*beta*10**9))
b=801880*A//10**6-24
a=5*1880*A//(6*10**6)-100
assert 5*b-4*A-6*a>=20
D0=A//2**40
D1=A//2**15
reserve=A//2**32
assert 4*A+1<=D0*(1<<43) and 4*A+1<=D1*(1<<18)
assert factorial(41)*(1<<43)**42<R
assert 68*4*A*factorial(42)*(1<<18)**42+A<R//2
assert 84*D0+D1+3<=a
a1=3*(a-reserve-100)
s=a1-3*42*D0
assert s>reserve and a1+reserve+3*100<=3*a
# Section 9: S-base thickening and extraction; then T vertical,
# T-base translation, low rows and final T-base residue extraction.
charge = a1 + reserve + 3*(1+1) + 3*(41+1+1+1)
assert charge == 3*a - 2*reserve - 162 < 3*a
g=lcm(*range(2,23))
g*=44*A//g+1
assert 44*A<g<=45*A and 22*reserve<g
assert 50*44*A*factorial(21)*F(g,reserve)**21<R
e=100*R
assert 24*e*factorial(20)*(e+1)**20<R**22
assert 26*e*factorial(21)*(e+1)**21+R<R**23
M=1500817361548655254536905144482021033383991463864258455627
bs=(16*M-1).bit_length()
B=256*M
Klog=252*(B-1).bit_length()+2*10**9*(24000*B-1).bit_length()
C=12+4*bs+Klog
assert (bs,Klog,C)==(194,426000049896,426000050684)
def run(n,d0,w,s,t0):
    assert d0>=max(w)*s
    D=3*d0**n//(prod(w)*s**n)
    assert 1<D<M//4
    f=upper(71+4*D,3,C+100*2048,n)+2
    t=f.bit_length()
    print("slots",n,"degree in S",D,"bits",D.bit_length(),"labels",71+4*D)
    print("criterion log2 ceiling plus two",f,"T3",t)
    assert t==t0
    assert (1<<t)-1>C+200*2048+4
    assert (1<<t)-1>(1<<210)+(24*B).bit_length()+10
    assert (1<<t)-1>4*10**16*(24000*B-1).bit_length()+10
    assert (1<<t)-1>(4*10**16+10)*(15*B-1).bit_length()+10
    assert (1<<t)-1>Klog+max(3*(16*M-1).bit_length(),4*bs+3)+14
    assert (2*D+2)*(2*D+1).bit_length()+(D+1).bit_length()<R**2
    assert comb(8*M+2,2)>24*M*2*D and 24*M*(8*M+1)<(1<<bs)**2
    assert 24*M*8>9*16*M
    assert 8*M*(24*M).bit_length()+2*bs+1<(1<<(2*bs))
    assert (24*M)**2<4*(1<<bs)**2
    assert 16*8*(D+2)**2<R**100
    assert 5*R**2+(2*R+1)*R**4<R**100//2
    assert R**4-10*R**2>1
    w0=(R+1)*R**4+R
    assert 32*(D+2)**2*w0<R**9 and R**10>R**9+1
    assert R**14*(R**64+R)<R**80
    assert R**4*(R+1)+2*R**64+4*R**80<R**100//2
    assert w0+4*R**80<R**100
    return D
old_a=4281*A//10**7
ds=run(18,ceil((2+26*F(89,100)*F(70,51))*A),[1+26*i for i in range(1,18)],3*(old_a-reserve-40-34*D0),232)
ds2=run(22,ceil((2+30*F(824,1000)*F(43,27))*A),[1+30*i for i in range(1,22)],s,216)
assert ds==234415769920759502749862088259383887434367
assert ds2==3002700430423764826139892154305384059
assert upper(4,2,16,2)+2==21404094458165090
assert upper(67,5,700*1104,18)+2==1418269632430524374045170
print("all arithmetic checks passed")
