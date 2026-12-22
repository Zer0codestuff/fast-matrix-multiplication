#!/usr/bin/env python3
"""Independent finite profile identifiability and physical two-phase/eight-phase cast replay."""
from fractions import Fraction as F
import itertools,json
from pathlib import Path
import numpy as np
from verify_actual_left_to_right_dot_rne import rn_store
from verify_dense_rne_only_projective_mask_optimal_spectral_debiasing import reduce
from verify_pure_pairwise_rne_phase_blind_sparse_crossing import branch
from verify_pure_pairwise_supercritical_shift_covariance import rr,twosum

def profile_checks():
    n=0
    for M in range(2,20):
        dom=[(b,u,v) for b in range(2) for u in range(1,M+1) for v in range(u,M+1)]
        law={k:1+((k[0]*503+k[1]*31+k[2]*77+M*17)%47) for k in dom}
        Z=sum(law.values());law={k:F(x,Z) for k,x in law.items()}
        for s,t in itertools.combinations(range(M+1),2):
            for b in range(2):
                U={(i,j):F(0) for i in range(3) for j in range(i,3)}
                for (p,u,v),q in law.items():
                    if p==b:U[(int(u<=s)+int(v<=s),int(u<=t)+int(v<=t))]+=q
                row=[sum(U.get((i,j),0) for j in range(3)) for i in range(3)]
                col=[sum(U.get((i,j),0) for i in range(3)) for j in range(3)]
                Q={(0,0):col[0],(2,2):row[2],(0,2):U[0,2]}
                Q[0,1]=row[0]-Q[0,0]-Q[0,2];Q[1,2]=col[2]-Q[0,2]-Q[2,2]
                Q[1,1]=row[1]-Q[1,2]
                assert Q==U
                assert Q[1,2]+Q[2,2]==sum(p for (b0,u,v),p in law.items() if b0==b and u<=s and v<=t)
                n+=1
    return n

def physical(H,w,n,sd):
    rng=np.random.default_rng(sd);p=H.bit_length()
    C=max(8,1<<(((w//H).bit_length()-1)//2));K=C*H
    qmax=round(F(32*C,9))
    pos=np.array([i*K//qmax for i in range(qmax)],dtype=np.int64)
    Q=[round(F(i*C, 9)*2) for i in range(8)]
    assert len(set(Q))==8
    out=[]
    for _ in range(n):
        X=rng.integers(H,2*H,w,dtype=np.int64)*rng.integers(H,2*H,w,dtype=np.int64)
        R=rn_store(X,p);Z=int(np.sum(X,dtype=np.int64));D=2*w*H
        plain=int(reduce(R,p))
        parts=[(plain,0)]+[branch(R,K,pos[:q],p)[:2] for q in Q[1:]]
        row=dict(plain=(plain-Z)/D, correct=(rr(Z,p)-Z)/D)
        for J in [2,4,8]:
            h=l=0
            for pair in parts[::8//J]:
                for t in pair:
                    h,e=twosum(h,t,p);l=rr(l+e,p)
            row[f'{J}_two']=float((F(h+l,J)-Z)/D)
            row[f'{J}_one']=float((F(rr(h+l,p),J)-Z)/D)
        out.append(row)
    summary={}
    for k in out[0]:
        a=np.array([t[k] for t in out]);summary[k]=dict(mean=float(np.mean(a)),mse=float(np.mean(a*a)))
    return dict(H=H,w=w,n=n,q=Q,period=K,products=w*n,summary=summary)

def main():
    out=dict(exact_profile_tables=profile_checks(),physical=[physical(1024,32768,192,5517),physical(4096,262144,96,7311)],
             scope="Exact ordered two-jump table reconstruction and same hardware precision int64 replay; finite estimates only.")
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2,sort_keys=True)+"\n")
    for x in out["physical"]:print(x["H"],x["w"],{k:v["mse"] for k,v in x["summary"].items()})
    print("ordered two-jump tables",out["exact_profile_tables"])
if __name__=="__main__":main()
