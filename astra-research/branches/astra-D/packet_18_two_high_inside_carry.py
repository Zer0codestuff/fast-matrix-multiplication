"""Triple contraction removes BOTH high poles at the carry level, universally over all lifts."""
from pathlib import Path
from itertools import product,combinations
from collections import Counter
import json
import numpy as np
from packet_18_two_high_inside import D,P,tangent,mat,subsolve
from packet_six_tangent_rank import projective,echelon

def lift(a,d):
    q=np.zeros(d,dtype=np.int64);q[:len(a)]=a
    return q
def quotient_map(z):
    p=next(i for i,v in enumerate(z) if v)
    assert z[p] in (-1,1)
    I=np.eye(len(z),dtype=np.int64)
    Q=np.array([I[i]-(z[i]*z[p])*I[p] for i in range(len(z)) if i!=p])
    assert not (Q@z).any()
    return Q
def tp(a,b,c):
    return np.einsum('i,j,k->ijk',a,b,c)
def red(f,R):return np.array(P.quotient(f,R),dtype=np.int64)
def rank(M):return len(echelon(np.array(list(M),dtype=np.int64)%3))
def relaxed_clean(H,E,Z):
    """Enumerate the two smallest factor rays, then solve exactly for the third."""
    sh=H.shape
    if not H.any():return dict(clean_rank_zero=True,candidates=0,witnesses=[])
    keep=[j for j in range(H.size) if j not in E];t=H.ravel()[keep]
    a,b,c=sorted(range(3),key=lambda j:sh[j])
    unit=[np.eye(s,dtype=np.int64) for s in sh]
    R=np.array([red(u,E)[keep] for u in np.eye(H.size,dtype=np.int64)],dtype=np.int64)
    Q=np.moveaxis(R.reshape(*sh,len(keep)),[a,b,c],[0,1,2])
    cnt=0;good=0;W=[]
    VV=np.array(list(projective(sh[b])),dtype=np.int64)
    for x in projective(sh[a]):
        B=np.tensordot(np.array(x,dtype=np.int64),Q,axes=1)
        V=np.einsum('ij,jkl->ikl',VV,B)%3
        for y,g in zip(VV,V):
            cnt+=1
            q=P.basis(g)
            if any(red(t,q)):continue
            if len(W)<20:
                idx=list(q.keys())
                ii=next(r for r in combinations(range(len(g)),len(q)) if rank(g[list(r)])==len(q))
                vv=np.zeros(sh[c],dtype=np.int64);vv[list(ii)]=subsolve(t,g[list(ii)])
                v=[None,None,None];v[a]=x;v[b]=y;v[c]=vv
                assert not red((Z-tp(*v)).ravel(),E).any()
                W.append([list(map(int,t)) for t in v])
            good+=1
    return dict(clean_rank_zero=False,candidates=cnt,one_clean_possible_pairs=good,witnesses=W)

def main():
    H0=json.load(open('packet_18_two_high_inside_result.json'))['rows']
    C=json.load(open('packet_18_inside_unknown_pairspace_result.json'))['rows']
    assert len(C)==1
    v=next(x for x in H0 if x['survives'])
    L=list(D.L0.values());R=[];Z=P.ZZ;sh=Z.shape
    da,db,dc=P.ds
    a,b,c=[lift(u,d) for u,d in zip([v['a'],v['base_B'],v['c']],sh)]
    def bal(t):
        t=np.asarray(t,dtype=np.int64)%3
        return np.where(t==2,-1,t)
    maps=[quotient_map(bal(t)) for t in (a,b,c)]
    W=np.einsum('ai,bj,ck,ijk->abc',*maps,Z)
    print('full compact shape',sh,'quotient',W.shape,flush=True)
    t0=np.asarray(v['explicit_tangent'],dtype=np.int64).ravel()
    F=(mat(D.B)-mat(b[:db])[:,None]*t0[None,:])%3
    for j,S in enumerate(C[0]['possible']):
        ids=S['basis_ids'];G=[L[i][0] for i in ids]
        B=mat([subsolve(u,G) for u in F]).T
        X=[]
        for i,k in enumerate(ids):
            _,a0,c0=L[k];f=[lift(t,d) for t,d in zip([a0,B[i],c0],sh)]
            y=[g@bal(t)%3 for g,t in zip(maps,f)]
            X.append(tuple(y))
        W0=W-sum((tp(*(bal(t) for t in u)) for u in X),np.zeros_like(W))
        assert not (W0%3).any(),j
        H=W0//3%3
        E=P.basis(mat([v for t in X for v in P.tan(t)]))
        H1=red(H.ravel(),E).reshape(H.shape)
        info=dict(basis_case=j,basis_indices=ids,ambient_shape=W.shape,tangent_envelope_rank=len(E))
        info.update(relaxed_clean(H1,E,H))
        print({k:v for k,v in info.items() if k!='witnesses'},flush=True)
        R.append(info)
        Path('packet_18_two_high_inside_carry_result.json').write_text(json.dumps(R,indent=2,default=lambda u:int(u))+'\n')
if __name__=='__main__':main()
