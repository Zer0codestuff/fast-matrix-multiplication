#!/usr/bin/env python3
"""Exact finite paired state guards + physically shared integer tapes; no assumed independent roundoff."""
from fractions import Fraction as F
import itertools, json, math
from pathlib import Path
import numpy as np
from verify_actual_left_to_right_dot_rne import rn_store
from verify_dense_rne_only_projective_mask_optimal_spectral_debiasing import reduce
from verify_pure_pairwise_rne_phase_blind_sparse_crossing import branch

def r2(s):
    k,r=divmod(s,2)
    return k+(r and k%2!=0)

def rr(x,p):
    z=abs(x); h=max(z.bit_length()-p,0)
    if not h:return x
    q,r=divmod(z,1<<h); half=1<<(h-1)
    return (1 if x>=0 else -1)*((q+(r>half or r==half and q%2))<<h)

def twosum(a,b,p):
    h=rr(a+b,p);v=rr(h-a,p);u=rr(h-v,p)
    e=rr(rr(a-u,p)+rr(b-v,p),p)
    assert a+b==h+e
    return h,e

def state(i,j,k):
    b1,d1=i;b2,d2=j
    y0=b1+b2+2*k;y=r2(y0)
    return y%2,r2(y0+d1+d2)-y

def eval_map(pairs):
    out={}
    for i,j in itertools.product(pairs,repeat=2):
        for k in (0,1):
            v=state(i,j,k)
            out[v]=out.get(v,F(0))+pairs[i]*pairs[j]/2
    return out

def exact_controls():
    n=0
    for d1,d2,b1,b2 in itertools.product(range(25),range(25),range(2),range(2)):
        outs=[state((b1,d1),(b2,d2),k)[1] for k in (0,1)]
        assert all(r>=0 for r in outs)
        assert sum(outs)==d1+d2
        assert sum(max(r-2,0) for r in outs)==max(d1+d2-4,0)
        if max(d1,d2)<=2:assert max(outs)<=2
        n+=1
    for r in range(1,151):
        v={(p,d):F(5+d*7+p*13+((r*p+d)%17)) for p,d in itertools.product(range(2),range(3))}
        D=sum(v.values());v={k:f/D for k,f in v.items()}
        y=eval_map(v)
        for d in (0,2):assert y[1,d]==(v[0,d]**2+v[1,d]**2)/2
    return dict(paired_cases=n, rational_six_state_laws=150)

T=(math.sqrt(2)-1)/2
def fixed(h):
    m,u=0.,0.
    for _ in range(100):
        A=T+m/2
        m,u=A*A+((h+u)**2+m*m+u*u)/4,-h*A-T*u
    A=T+m/2
    assert abs(m-(A*A+((h+u)**2+m*m+u*u)/4))<2e-15
    return m,u

def cash(rho):
    h=rho-1
    return h*h/2-fixed(h)[0]

def area():
    M=16384
    J=[cash(1+j/M) for j in range(M+1)]
    assert all(a<=b+1e-14 for a,b in zip(J,J[1:]))
    # Numeric quadrature diagnostic; the exact monotonicity and contraction are analytic.
    return dict(uniform_lower=sum(J[:-1])/M,uniform_upper=sum(J[1:])/M,
                uniform_mid=sum(cash(1+(j+.5)/M) for j in range(M))/M,
                antipodal=cash(1), single_variance=T, two_variance=(T+cash(1))/2)

def physical(H,w,n,s,J=4):
    p=H.bit_length(); C=1<<(((w//H).bit_length()-1)//2);K=C*H
    Q=[round(F(8*C,9)*F(2*i,J)) for i in range(J)]
    pos=np.array([i*K//max(Q) for i in range(max(Q))],dtype=np.int64)
    rng=np.random.default_rng(s);E=[];dist=[];comb=[]
    for _ in range(n):
        X=rng.integers(H,2*H,w,dtype=np.int64)*rng.integers(H,2*H,w,dtype=np.int64)
        R=rn_store(X,p)
        D=2*w*H
        Z=int(np.sum(X,dtype=np.int64));mat=X.reshape(-1,K)
        main=[];sub=[];true=[];parts=[]
        for q in Q:
            if q==0:
                u,v=int(reduce(R,p)),0;ss=0
            else:
                u,v,_=branch(R,K,pos[:q],p);ss=int(np.sum(mat[:,pos[:q]],dtype=np.int64))
            main.append(u);sub.append(v);true.append(ss);parts.extend((u,v))
        assert all(a>=b for a,b in zip(main,main[1:]))
        es=np.asarray([u-(Z-ss) for u,ss in zip(main,true)],dtype=float)/D
        idx=J//2
        dist.append(F(main[0]-main[idx],D))
        E.append(es)
        h=l=0
        for x in parts:
            h,t=twosum(h,x,p);l=rr(l+t,p)
        est=(F(h+l,J)-Z)/D
        ref=(F(sum(parts),J)-Z)/D
        comb.append([float(est),float(ref),float(est-ref)])
    E=np.array(E);comb=np.array(comb)
    pred=np.array([[cash(abs(x-y)/(2*C)*(F(9,4)-F(3,2*H)+F(1,4*H*H))) for y in Q] for x in Q],dtype=float)
    return dict(H=H,w=w,n=n,C=C,K=K,shift_counts=Q, products=w*n,
                mean=E.mean(axis=0).tolist(), covariance=np.cov(E.T).tolist(),predicted_covariance=pred.tolist(),
                half_shift_count_distribution={str(j):dist.count(j) for j in sorted(set(dist))},
                ordinary_mse=float(np.mean(E[:,0]**2)), averaged_two_word_mse=float(np.mean(comb[:,0]**2)),
                combined_ideal_mse=float(np.mean(comb[:,1]**2)), max_two_word_error=float(np.max(abs(comb[:,2]))))

def main():
    a=exact_controls();a["kernel"]=area()
    a["physical"]=[physical(1024,32768,192,5517),physical(4096,262144,96,7311)]
    a["scope"]="Exact state guards; quadrature and physical covariance diagnostics; no finite-H equality declared."
    Path(__file__).with_suffix('.json').write_text(json.dumps(a,indent=2,sort_keys=True)+"\n")
    for x in a["physical"]:print(x["H"],x["w"],x["ordinary_mse"],x["averaged_two_word_mse"],x["covariance"][0][2],x["predicted_covariance"][0][2])
    print(a["kernel"])
if __name__=="__main__":main()
