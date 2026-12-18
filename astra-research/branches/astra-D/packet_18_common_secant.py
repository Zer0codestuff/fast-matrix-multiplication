"""Codim-one Segre envelope: all secants must share one quotient direction."""
from collections import defaultdict, Counter
from itertools import product,combinations
from pathlib import Path
import numpy as np
import json
from packet_18_exact_secant_floor import A, mat, reduce_visible, possible, projective, echelon
P=A.P

def affine_zero(N):
    n=len(N)-1
    R={};K=[]
    for i,r in enumerate(N[1:]):
        v=r.ravel();w=np.eye(n,dtype=np.int64)[i]
        for j,(u,p) in R.items():
            a=v[j];v=(v-a*u)%3;w=(w-a*p)%3
        z=np.flatnonzero(v)
        if not len(z):K.append(w);continue
        j=int(z[0]);a=v[j];R[j]=(v*a%3,w*a%3)
    v=-N[0].ravel()%3;w=np.zeros(n,dtype=np.int64)
    for j,(u,p) in R.items():
        a=v[j];v=(v-a*u)%3;w=(w+a*p)%3
    if v.any():return
    assert len(K)<=4
    for a in product(range(3),repeat=len(K)):
        yield (w+(mat(a)@mat(K) if K else 0))%3

def rank_two_first_parts(M):
    r,c=M.shape
    L=mat(echelon(M.T))
    assert len(L)==2
    pv=[next(i for i,x in enumerate(z) if x) for z in L]
    uv=[mat(t)@L%3 for t in projective(2)]
    for v,w in combinations(uv,2):
        a,b=v[pv];c,d=w[pv]
        det=(a*d-b*c)%3;assert det
        row=(d*M[pv[0]]-c*M[pv[1]])*det%3
        if not row.any():raise RuntimeError('rank-two inconsistent')
        yield np.outer(v,row).ravel()%3

def candidate(H,envelopes,C,with_keys=False):
    out=[]
    for ax in range(3):
        q,p=(ax+1)%3,(ax+2)%3
        F0=np.moveaxis(H,ax,0)[P.ds[ax]:]
        if (q,p)!=tuple(sorted((q,p))):F0=F0.transpose(0,2,1)
        n,m=F0.shape[1:];b,c=P.ds[q],P.ds[p]
        def exp(v):
            x=np.zeros((n,m),dtype=np.int64)
            x[:b,:c]=np.asarray(v).reshape(b,c)
            return x
        E=[exp(x) for x in envelopes[ax].values()]
        EM=P.basis([x.ravel() for x in E])
        D=echelon([P.quotient(f.ravel(),EM) for f in F0]);r=len(D)
        if r!=C-1:continue
        DM=P.basis([*[x.ravel() for x in E],*D])
        groups=defaultdict(list);envelope=[];Nsplit=0;Nmat=0
        for t in projective(r):
            new=(mat(t)@mat(D)%3).reshape(n,m)
            v,N=reduce_visible(new,E,b,c)
            if v<2:
                if possible(N,2-v) is not False:envelope.append(t)
                continue
            if v>2:continue
            for s in affine_zero(N):
                H0=(new+np.tensordot(s,mat(E),axes=1))%3
                Nmat+=1
                for a in rank_two_first_parts(H0):
                    k=P.quotient(a,DM)
                    e=next((x for x in k if x),0)
                    if e:
                        groups[tuple(e*x%3 for x in k)].append(t)
                        Nsplit+=1
        L=echelon(envelope)
        hist=Counter(len(echelon([*L,*S])) for S in groups.values())
        mx=max(hist,default=len(L))
        out.append(dict(axis=ax,quotient_rank=r,low_visible_span=len(L),distinct_common_quotient_lines=len(groups),
                        rank_two_completions=Nmat,splits_with_outside=Nsplit,hist=hist,best_span=mx,excludes=mx<r,
                        **({"keys":[k for k,L2 in groups.items() if len(echelon([*L,*L2]))==r]} if with_keys else {})))
    return out

if __name__=='__main__':
    allinfo=[]
    for old in (5,6,7):
        E=json.load(open(f'packet_18_multi_old_helper_screen_{old}_result.json'))['rows']
        targets={r['extension']:[q['helpers'] for q in r['not_excluded']] for r in E}
        for i,(k,L) in enumerate(A.D.GG.items()):
            if i not in targets or not targets[i]:continue
            R=A.D.test(i,k,[*A.D.L0.values(),*L],include_rows=True)
            assert R
            for ids in targets[i]:
                _,H=A.updated(ids)
                out=candidate(H,R['envelope_rows'],old+1)
                row=dict(old_helpers=ids,extension=i,secant=out)
                print(row,flush=True)
                allinfo.append(row)
    Path('packet_18_common_secant_result.json').write_text(json.dumps(dict(sha=A.h,rows=allinfo),indent=2)+'\n')
