#!/usr/bin/env python3
from itertools import product,combinations
from random import Random
from fmm_C935_subfield_rectangle_replay import field
def run(poly,d,w,n_stars):
    Q,A,N,M,_=field(3,poly)
    tbl=[[M(i,j) for j in range(Q)] for i in range(Q)]
    def m(a,b):return tbl[a][b]
    def sub(a,b):return A(a,N(b))
    def half(a):return A(a,a)
    def mul(g,j):
        a,x,c=g; aa,xx,cc=j
        return (A(a,aa),A(x,xx),A(A(c,cc),half(sub(m(a,xx),m(x,aa)))))
    def type_(a,x):return sub(x,a)//(Q//3)
    def sr(t):return (A(3,t), A(A(3,t),1)) if Q==27 else (A(3,t),A(3,t))
    V=list(range(3**d))
    q=3**(d//2)
    if q==3: aq=lambda a,b:(a+b)%3; mq=lambda a,b:a*b%3
    else: _,aq,_,mq,_=field(3,[1,0])
    def ev(v,l):return aq(mq(v//q,l),v%q)
    def physical(g,s,r,v):
        a,x,c=g
        aa=A(a,m(s,v)); xx=A(x,m(r,v))
        b=sub(c,half(m(a,x)))
        bb=sub(sub(b,m(m(s,x),v)),half(m(m(s,r),m(v,v))))
        return (aa,bb),(xx,A(bb,m(aa,xx)))
    def direct(i,j,k,ll,rr):
        ci=ev(i,ll) if ll<w-1 else None
        ck=ev(i,rr) if rr<w-1 else None
        ap=int(j==i) if ll==w-1 else int(j!=i and ev(j,ll)==ci)
        bp=-int(k==i) if rr==w-1 else int(k!=i and ev(k,rr)==ck)
        sh=int(ll==rr and ll<w-1 and ev(j,ll)==ci and ev(k,rr)==ci)
        return ap*bp-sh
    def derived(u,v,ll,rr):
        if ll==rr and ll<w-1:
            return -int((u==0 or v==0) and ev(u,ll)==ev(v,ll)==0)
        aa=int(u==0) if ll==w-1 else int(u!=0 and ev(u,ll)==0)
        bb=-int(v==0) if rr==w-1 else int(v!=0 and ev(v,rr)==0)
        return aa*bb
    rng=Random(81+Q)
    cross=tape=0
    for _ in range(512):
        a,x,b=(rng.randrange(Q) for i in range(3)); g0=(a,x,A(b,half(m(a,x))))
        s,r=sr(type_(a,x))
        i,u,v=rng.sample(V,3)
        g=mul(g0,(m(s,i),m(r,i),0))
        left,_=physical(g0,s,r,A(i,u))
        _,right=physical(g0,s,r,A(i,v))
        aa,bb=left; xx,yy=right
        delta=sub(sub(yy,bb),m(aa,xx)); lam=sub(v,u)
        assert delta==half(m(m(s,r),m(lam,lam)))
        assert (aa,xx,A(bb,half(m(aa,xx))))==mul(mul(g,(m(s,u),m(r,u),0)),(0,m(r,lam),0))
        # Type translation is checked in the prime-field quotient.
        assert type_(a,x)==type_(g[0],g[1])
        assert type_(aa,xx)==(type_(a,x)+m(r,lam)//(Q//3))%3
        cross+=1
    for i in (0,1,V[-1]):
        for u,v in product(V,repeat=2):
            for ll,rr in product(range(w),repeat=2):
                predicted=0 if u==v else derived(u,v,ll,rr)
                assert direct(i,A(i,u),A(i,v),ll,rr)+int(u==v==0 and ll==rr)==predicted
                tape+=1
    overlap=max_size=0
    for _ in range(n_stars):
        a,b=rng.randrange(Q),rng.randrange(Q)
        for l in range(w-1):
            supports=[]
            for x in range(Q):
                s,r=sr(type_(a,x)); u=m(s,r)
                keys=set()
                for z in V:
                    if not z or ev(z,l):continue
                    xx=A(x,m(r,z));delta=half(m(u,m(z,z)))
                    keys.add((xx,A(A(b,m(a,xx)),delta)))
                assert len(keys)==q-1
                supports.append(keys)
            for s,t in combinations(supports,2):
                assert len(s&t)<=2
                max_size=max(max_size,len(s&t))
                overlap+=1
    print(f"Q={Q} k={len(V)} w={w} group crossings={cross} literal coefficient checks={tape} pairwise support checks={overlap} max intersection={max_size}")
if __name__=="__main__":
    run([1,2,0],2,3,20)
    run([2,1,0,0],4,4,10)
    print("ALL PASS")

