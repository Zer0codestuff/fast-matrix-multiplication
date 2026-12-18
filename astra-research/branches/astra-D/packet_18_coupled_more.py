"""Vectorized conservative screening of both remaining six-helper sets and the single seven-helper set."""
from pathlib import Path
from itertools import product
from collections import Counter
import json
import numpy as np
from packet_18_common_secant import A,P,mat,echelon,candidate

def test(r0,H,env,keys):
    da,db,dc=P.ds
    aa,bb,cc=H.shape
    F0=H[da:];E0=env[0]
    def exp(v):
        x=np.zeros((bb,cc),dtype=np.int64);x[:db,:dc]=mat(v).reshape(db,dc);return x
    EM=P.basis([exp(x).ravel() for x in E0.values()])
    S=mat(echelon([P.quotient(f.ravel(),EM) for f in F0]))
    points=tuple((a,b,c) for a,b,c in product(range(da),range(bb),range(cc)) if b>=db or c>=dc)
    dim=len(points)
    clean=[tuple(f[b*cc+c] if a==i else 0 for a,b,c in points) for i in range(da) for f in S]
    span_B=[tuple(f[a*dc+c] if b==j and c<dc else 0 for a,b,c in points)
            for j in range(db,bb) for f in env[1].values()]
    span_C=[tuple(f[a*db+b] if c==j and b<db else 0 for a,b,c in points)
            for j in range(dc,cc) for f in env[2].values()]
    p=P.basis(clean+span_B+span_C)
    target=tuple(H[a,b,c] for a,b,c in points)
    remain=P.quotient(target,p)
    if not any(remain):
        return dict(matrix_rank=len(p),possible=len(keys),keys_tried=len(keys),residual_hists={},surviving=keys)
    unknown=sorted(set(range(dim))-set(p))
    r0={a:(tuple(i for i,(v,b,c) in enumerate(points) if v==a),tuple(b*cc+c for v,b,c in points if v==a)) for a in range(da)}
    survive=[];hist=Counter()
    for j in range(0,len(keys),192):
        Q=mat(keys[j:j+192]);nq=len(Q)
        R=np.zeros((nq,da,dim),dtype=np.int8)
        for a,(indices,coeffs) in r0.items():R[:,a,indices]=Q[:,coeffs]
        for k,r in p.items():R=(R-R[:,:,k,None]*np.array(r,dtype=np.int8))%3
        R=R[:,:,unknown]
        target=[remain[i] for i in unknown]
        for k,U in zip(keys[j:j+192],R):
            W=P.basis(U);res=P.quotient(target,W)
            r=int(sum(x!=0 for x in res));hist[r]+=1
            if not r:survive.append(k)
    return dict(matrix_rank=len(p),possible=len(survive),keys_tried=len(keys),residual_hists=hist,surviving=survive[:6])

if __name__=='__main__':
    O=[]
    for n in (6,7):
        S=json.load(open(f'packet_18_multi_old_helper_screen_{n}_result.json'))['rows']
        G=list(A.D.GG.items())
        for s in S:
            ex=s['extension'];k,L=G[ex];D=A.D.test(ex,k,[*A.D.L0.values(),*L],include_rows=True)
            for r in s['not_excluded']:
                old=r['helpers'];_,H=A.updated(old)
                cand=candidate(H,D['envelope_rows'],n+1,with_keys=True)
                assert len(cand)==1 and cand[0]['axis']==0
                T=test(r,H,D['envelope_rows'],cand[0]['keys'])
                row=dict(extension=ex,old=old,**T);O.append(row)
                print({k:v for k,v in row.items() if k!='surviving'},flush=True)
                Path('packet_18_coupled_more_result.json').write_text(json.dumps(O,indent=2,default=lambda u:int(u))+'\n')
