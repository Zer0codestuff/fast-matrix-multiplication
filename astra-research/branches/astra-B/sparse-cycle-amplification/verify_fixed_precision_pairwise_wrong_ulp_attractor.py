#!/usr/bin/env python3
"""Exact lower-mass polynomial bounds on the actual fixed-p pairwise law."""
import argparse
from fractions import Fraction as F
from bisect import bisect_left
import json
from pathlib import Path
import numpy as np


def RN_units(s,H,target=0):
    """s=H(K_left+K_right)/H, pre-round average on units 1/(2H)."""
    d=2 if s<4*H else 4 # at the exact 4 boundary either grid returns 4H
    q,r=divmod(s,d)
    return (q+int(2*r>d or (2*r==d and q%2!=target)))*d//2


def init(H):
    hist=np.zeros(4*H+1,dtype=np.int64)
    Y=np.arange(H,2*H,dtype=np.int64)[None,:]
    for lo in range(H,2*H,128):
        W=np.arange(lo,min(lo+128,2*H),dtype=np.int64)[:,None]*Y
        D=np.where(W<2*H*H,H,2*H)
        q,r=W//D,W%D
        K=(q+((2*r>D)|((2*r==D)&((q%2)==1))))*D//H
        hist+=np.bincount(K.ravel(),minlength=len(hist))
    assert hist.sum()==H*H
    return hist.tolist()


def exact_lower_update(P,R,C):
    scale=1<<C
    n=len(P)
    nz=[i for i,p in enumerate(P) if p]
    lo,hi=nz[0],nz[-1]
    # One coefficient is at most (sum(P))²≤2^(2C). Use enough
    # bytes that there are no carries between distinct convolution coefficients.
    word=(2*C+8)//8
    word=max(word,(2*C+1+7)//8)
    base=int.from_bytes(b''.join(p.to_bytes(word,'little') for p in P[lo:hi+1]),'little')
    raw=(base*base).to_bytes((2*(hi-lo)+1)*word,'little')
    raw=memoryview(raw)
    out=[0]*n
    for j in range(2*(hi-lo)+1):
        p=int.from_bytes(raw[j*word:(j+1)*word],'little')
        out[R[2*lo+j]]+=p
    assert sum(out)==sum(P)**2
    return [p//scale for p in out]


def nai(H,Q,target):
    # All actual p-bit words of the initial interval in H-units.
    K=list(range(H,2*H))+list(range(2*H,4*H+1,2))
    min_nonzero=min(abs(x-Q) for x in K if x!=Q)
    max_ratio=max(F(abs(RN_units(x+Q,H,target)-Q),abs(x-Q)) for x in K if x!=Q)
    assert max_ratio<=F(2,3)
    return K,min_nonzero,max_ratio


def calc(p,target,counts):
    H=1<<(p-1)
    Q=9*H//4-2*target if p>=5 else 2*H
    K,dmin,ratio=nai(H,Q,target)
    D=max(abs(x-Q) for x in K)
    depth=2*(p-1)+8
    C=96
    scale=1<<C
    P=[n*(scale//(H*H)) for n in counts]
    assert sum(P)==scale
    R=[RN_units(s,H,target) for s in range(8*H+1)]
    history=[]
    for k in range(1,depth+1):
        P=exact_lower_update(P,R,C)
        if k>=2*(p-1)-2:
            missing=scale-sum(P)
            M_up=F(sum(a*(i-Q)**2 for i,a in enumerate(P))+missing*D*D,scale)
            history.append(dict(height=k,mass_omitted_upper=str(F(missing,scale)),
                                second_moment_upper=str(M_up),moment_display=float(M_up),
                                mass_at_attractor_lower=str(F(P[Q],scale))))
    M=F(history[-1]['second_moment_upper'])
    rate=2*ratio*ratio+2*(1-ratio*ratio)*M/(dmin**2)
    assert rate<1
    mu=F((3*H-1)**2,4*H*H)
    true_R=(9*H//4)-2
    ulp_bias=(F(Q,H)-mu)/(F(2,H))
    ulp_CR=(F(true_R,H)-mu)/(F(2,H))
    return dict(p=p,H=H,target_parity=target,initial_exact_pairs=H*H,Q=Q,correct_terminal= true_R,
                ulp_bias=str(ulp_bias),ulps_terminal_bias=str(ulp_CR),
                contract_after_width=1<<depth,contract_ratio_upper=str(rate),
                mistake_event=(Q!=true_R),minimum_nonzero_distance=dmin,
                exact_single_error_lipschitz=str(ratio),history=history)


def independent_prefix_checks():
    checks=0
    C=96
    scale=1<<C
    for p in (4,5,6):
        H=1<<(p-1)
        K=list(range(H,2*H))+list(range(2*H,4*H+1,2))
        def brute(num,den,target=0):
            j=bisect_left(K,F(num,den))
            if num==K[j]*den: return K[j]
            a,b=K[j-1:j+1]
            u,v=num-a*den,b*den-num
            if u!=v: return a if u<v else b
            aodd=(a if a<2*H else a//2)&1
            bodd=(b if b<2*H else b//2)&1
            assert aodd!=bodd
            return a if aodd==target else b
        brute_init=[0]*(4*H+1)
        for X in range(H,2*H):
            for Y in range(H,2*H):
                brute_init[brute(X*Y,H)]+=1
                checks+=1
        assert brute_init==init(H)
        R=[RN_units(z,H) for z in range(8*H+1)]
        for a in K:
            for b in K:
                assert R[a+b]==brute(a+b,2)
                assert RN_units(a+b,H,1)==brute(a+b,2,1)
                checks+=2
        raw=brute_init
        den=(H*H)
        P=[v*(scale//den) for v in raw]
        for _ in range(3):
            new=[0]*len(raw)
            for i,a in enumerate(raw):
                if a:
                    for j,b in enumerate(raw):
                        if b:
                            new[brute(i+j,2)]+=a*b
                            checks+=1
            den*=den
            assert scale%den==0 and sum(new)==den
            P=exact_lower_update(P,R,C)
            assert P==[v*(scale//den) for v in new]
            raw=new
    return checks


if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--pmax',type=int,default=13)
    ns=a.parse_args()
    res=[]
    odd=[]
    for p in range(4,ns.pmax+1):
        counts=init(1<<(p-1))
        r=calc(p,0,counts)
        res.append(r)
        if p>=5:
            cure=calc(p,1,counts)
            odd.append(cure)
            assert not cure['mistake_event']
        print({k:r[k] for k in ('p','H','Q','correct_terminal','ulp_bias','contract_after_width')},
              'M_upper',r['history'][-1]['moment_display'],flush=True)
    rep=dict(independent_prefix_checks=independent_prefix_checks(),method='exact componentwise lower mass, carry-free polynomial squares, 96-bit probability grid',
             exact_product_pairs=sum(r['initial_exact_pairs'] for r in res),
             precisions=res,ties_odd_additions=odd)
    Path('FIXED-PRECISION-PAIRWISE-WRONG-ULP-ATTRACTOR-REPLAY.json').write_text(json.dumps(rep,indent=2,sort_keys=True)+'\n')
