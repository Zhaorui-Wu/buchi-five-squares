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

def check(a,s,n,klog):
    Flog=upper(a,s,klog,n)
    top=(Flog+2).bit_length()
    assert (1<<top)>Flog+2
    print(n,s,'a bits',a.bit_length(),'T3',top)
    return top

def test():
    # Length 18. amp_check.py certifies the contacts and removal steps.
    e1=135092
    Amin=1<<45
    assert 34*(Amin//(1<<40))+1>=36
    assert R**13*2<R**14
    assert 34*(1<<5)+(24965*Amin+10**9-1)//10**9+1<=Amin
    # 'e' below bounds the worst case over the full allowed interval.
    A=1<<300
    e=56*((172*A+50)//51)*factorial(17)*e1**17+A
    assert 19*e*factorial(16)*(e+1)**16<2**11025<R**10
    assert 22*e*factorial(17)*(e+1)**17+R<2**11675<R**11
    D=(56*337255*10**4*factorial(17)*e1**17+10**9)//734
    assert D.bit_length()==367 and (2*D-1).bit_length()==368
    print('D',D)
    t=check(44+(2*D+1)*(2*D+2),3,18,40*(r+(368<<422)))
    assert (1<<t)>(368<<426)+2
    t0=check(112,25,17,700*r)
    t1=check(126,26,17,700*(r+(20<<422)))
    assert (1<<t1)>(20<<426)+2
    t2=check(42,5,17,700*r)
    t3=check(56,6,17,700*(r+(20<<422)))
    return t,t0,t1,t2,t3
if __name__=='__main__':
    assert test()==(1223,87,504,80,497)
    assert check(48,4,17,80*r)==76
    assert check(118,24,17,80*r)==84
    print("all integer budget checks passed")
