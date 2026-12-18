"""Find possible new saturated pair-space directions for the p-in-S tangent profile."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import math,json
import numpy as np
from packet_18_two_high_pairspace_mod9 import D,P,subsolve,mat,smith
from packet_six_tangent_rank import projective,echelon

def kernel(A,n):
    V=mat(echelon(A));p=[next(i for i,v in enumerate(r) if v) for r in V]
    K=[]
    for j in range(n):
        if j in p:continue
        x=np.zeros(n,dtype=np.int64);x[j]=1
        for i,col in enumerate(p):x[col]=-V[i,j]%3
        assert not (V@x%3).any() if len(V) else True
        K.append(x)
    return K

def run():
    Z=P.ZZ;F=Z.transpose(1,2,0).reshape(Z.shape[1],-1)
    w,E,C=smith(F.T.tolist())
    da,db,dc=P.ds;na,nb,nc=Z.shape
    EE=np.asarray(E,dtype=np.int64)
    Q0=P.basis(EE%3);d=na*nc-len(Q0)
    core=json.load(open('packet_18_two_high_inside_result.json'))['rows']
    O=[q for q in core if q['survives']]
    L=list(D.L0.values())
    def lift(x,y):
        a,b=np.zeros(na,dtype=np.int64),np.zeros(nc,dtype=np.int64)
        a[:da]=x;b[:dc]=y
        return np.outer(b,a).ravel()
    complement=[j for j in range(na*nc) if j not in Q0]
    def reduced(t):return np.array(P.quotient(t%3,Q0),dtype=np.int64)[complement]
    def mods(L0):
        p,a,c=L0;r=lift(a,c);s=subsolve(r%3,EE%3);u=s@EE
        assert not ((r-u)%3).any()
        v=reduced((r-u)//3)
        ia,ic=np.zeros(na,dtype=np.int64),np.zeros(nc,dtype=np.int64)
        ia[:da]=a;ic[:dc]=c
        V=[*(reduced(np.outer(ic,t).ravel()) for t in np.eye(na,dtype=np.int64)),
            *(reduced(np.outer(t,ia).ravel()) for t in np.eye(nc,dtype=np.int64))]
        R=P.basis(V)
        if not any(P.quotient(v,R)):return None
        return dict(n0=kernel(R.values(),d),n1=kernel([*R.values(),v],d))
    K=[mods(t) for t in L];print('no lift in W8 individually',sum(w is not None for w in K),flush=True)
    total=Counter();stats=[]
    for row in O:
        p0=L.index(next(t for t in L if list(t[0])==row['base_pair']));wins=[]
        for ids in combinations(range(len(L)),6):
            if len(echelon([L[i][0] for i in ids]))!=6:continue
            bad=[i for i in sorted(set([p0,*ids])) if K[i] is not None]
            R=P.basis([u for i in bad for u in K[i]['n1']])
            r=d-len(R)
            if not r:
                total['all_allowed_subspaces_intersect_zero']+=1;continue
            A0=mat(kernel(R.values(),d))
            eq=[mat(K[i]['n0'])@A0.T%3 for i in bad]
            if any(not v.any() for v in eq):
                total['always_violates_some_nonzero_requirement']+=1;continue
            num=0
            for k in range(len(bad)+1):
                for I in combinations(range(len(bad)),k):
                    q=P.basis([v for i in I for v in eq[i]])
                    num+=(-1)**k*3**(r-len(q))
            if not num:
                total['proper_subspaces_cover']+=1;continue
            total['survived']+=1
            g=dict(base_index=p0,basis_ids=ids,must_lift_outside_mod3=bad,ambient_dim=d,allowed_subspace_dim=r,allowed_projective_lines=(num//2 if bad else (num-1)//2))
            if r<=9:
                pp=[]
                for x in projective(r):
                    t=mat(x)
                    if any(not (u@t%3).any() for u in eq):continue
                    z=np.zeros(na*nc,dtype=np.int64);z[complement]=t@A0%3
                    pp.append(z.tolist())
                assert len(pp)==g['allowed_projective_lines']
                g['candidate_directions']=pp
            wins.append(g)
        stats.append(dict(p0=p0,possible=wins))
    out=dict(sha=P.h,W8_individually_unliftable=sum(w is not None for w in K),counts=dict(total),rows=stats)
    Path('packet_18_inside_unknown_pairspace_result.json').write_text(json.dumps(out,indent=2,default=lambda u:int(u))+'\n')
    print(dict(total),flush=True)
if __name__=='__main__':run()
