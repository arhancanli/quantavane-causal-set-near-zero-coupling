#!/usr/bin/env python3
"""A second derivation of the constants of Theorem 1 (every real b within 0.12 of a multiple of 2 pi), independent of
explicit_range_constants.py.

There is no table, no entropy function and no interval package.  Entropies are replaced by logarithms of binomial sums at
N = 10^7 (lgamma), and every constant is computed from the earlier ones as the smallest (largest) admissible value, in the
order of the proof.  Only the free parameters are given.  Floating-point arithmetic, standard library only.
The final gain has to be larger than g = 0.0014.  Beyond b = 0.12 it is not, which shows that the test can fail.
Last line: RESULT ALL CHECKS PASSED
"""
import sys
from math import lgamma, log, sqrt, cos, comb
N=10**7
def lb(m,k): return (lgamma(m+1)-lgamma(k+1)-lgamma(m-k+1))/log(2)
def sub(t,d):     # (1/N) log2 #subsets of size <= dN of a tN-set
    m=round(t*N); k=int(d*N)+1
    if 2*k>=m: return m/N
    r=k/(m-k+1)   # sum of the geometric majorant below the top term
    return (lb(m,k)-log(1-r)/log(2))/N
cost=lambda t,d: t-sub(t,d)
def fix(f,x,n=200):
    for _ in range(n): x=f(x)
    return x
def chain(b,K,a,p0,e1,e2,e3,be2,aA,aB,quiet=False):
    lossL=-log(cos(b/2))/log(2); x0=lossL/4+1e-8
    y=x0
    for _ in range(60):
        u=x0+y; s=.5-sqrt(u); y=2*sqrt(u)*u/(s-2*u/s)
    sg=x0+y+1e-8; s1=.5-sqrt(x0+y); pair=2-log(3)/log(2)
    r2=cost(e2,be2); r3=cost(e3,sg/be2)
    assert e1>sg/r2 and s1>e1+e2
    # worst split of the cost between X1 and X4, scanned
    e4=max((sg-r2*l)/r3+sg/(e1-l) for l in [sg/r2*i/400 for i in range(401)])
    Lm=fix(lambda v: sg/(pair*(s1-2*v)),0.)
    sA=s1-e1-e2-e4-2*Lm; sB=s1-e3-2*Lm
    zA=sg/(sA-sg/(aA/4)); zB=sg/(sB-sg/(aB/2))
    assert .5*(aA-zA)*(aB-zB)>sg and sA>4*sg/aA and sB>2*sg/aB
    rate=lambda e:min(cost(sB-e,aA),cost(sA-e,aB),cost(sB/2-e,zA),pair*(s1-e)/2,cost(s1-e,a))
    eta=fix(lambda e: sg/rate(e),.005,60)
    kap=.03
    for _ in range(30):
        s2=s1-kap; w=sg/(s2-2*sg/s2); s3=s1-eta-w
        lg3=log(3)/log(2); th=lg3*eta/(.75*p0); need=(x0+eta**2/4+1e-8)/(1-th)
        assert p0*(p0/2-lg3*eta)>x0+eta**2/4
        def G1(r):
            t=s3-r
            return min(cost(t,a+eta),cost(a-eta-r,eta),a-eta-r)
        r1=fix(lambda r:need/G1(r),.01,60); et1=eta+r1
        r2_=fix(lambda r:need/min(cost(s3-r-et1,a),a-eta-r-et1),.01,60); et2=eta+r2_
        r3_=fix(lambda r:need/min(cost(s3-r-et2,a),a-r-et2,pair/2*(s3-r-et2)),.01,60); et3=eta+r3_
        kap=max(2*eta,et1+et3)
    mu=(1-kap)/2; mx=1-s1+w; rx=w+sg/(p0-w)
    assert rx<p0 and ((a-rx)/2-w)*((a-kap)/2-w)>sg and ((a-eta)/2-w)**2>sg and (a-eta-w)**2>sg
    assert .98*(1-lossL)*p0/2>lg3*et1
    Ga=9
    for i in range(1,1501):
        p=p0*i/1500; r=2*p
        if p>w: r=min(r,w+sg/(p-w))
        Ga=min(Ga,mu-sub(mu,p)-sub(mu,r)-r)
    c=a-kap; lo=a-rx-kap; assert (lo/2-w)*(c/2-w)>sg and lo>rx
    for i in range(1201):
        p=lo+(p0-lo)*i/1200; r=w+sg/(p-w)
        assert mu-sub(mu-c,p)-sub(mu,r)-r>c
    q=2*cos(b/2)
    if K==1: g0=0.
    else: g0=max(min(t*lossL,log(1+2*sum(comb(t,j) for j in range(K))/q**t)/log(2)) for t in range(1,200))
    gp=g0*(2*mx+et2)
    g=min((a-kap-gp)/2,a-kap-gp,pair/2*mu-gp,cost(mu,a)-gp,Ga-gp)-kap/4-mx*lossL
    if not quiet: print('K=%d b=%.4f'%(K,b),'x0 %.4e sigma %.4e eta %.5f eta1 %.4f kappa %.4f rx %.4f gamma0 %.4f Ga %.4f final gain %.5f'%(x0,sg,eta,et1,kap,rx,g0,Ga,g))
    return g
ok=True
P=dict(a=.114,p0=.095,e1=.039,e2=.1144,e3=.1728,be2=.0208,aA=.0492,aB=.0413)
for b in (.12,.10,.05,.0175):
    for K in (1,2,3,4):
        g=chain(b,K,**P); ok&= g>.0014
for b in (.121,.1225,.125):          # control: outside the range of the theorem the same parameters must not work
    try: g=chain(b,4,quiet=True,**P); ok&= g<=.0014; print('beyond the range: b',b,'gain',g)
    except AssertionError: print('beyond the range: b',b,'an inequality does not hold')
print('RESULT ALL CHECKS PASSED' if ok else 'RESULT A CHECK FAILED')
sys.exit(not ok)
