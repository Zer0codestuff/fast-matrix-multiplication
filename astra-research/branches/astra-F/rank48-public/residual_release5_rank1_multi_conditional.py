#!/usr/bin/env python3
"""Matroid quotient obstruction for simultaneous singleton rank-one exterior slices."""
from pathlib import Path
from itertools import product,combinations
from functools import lru_cache
import json,time
from residual_release5_rank1_contraction_support import makepal,outer_word,rank_cut
from residual_release4_outer_matroid_deficiency import spaces,T2
from residual_structure import rank
D=Path(__file__).resolve().parent
N='4x4x4_48_201'
M=3
S=spaces(3)
B={u:makepal(u) for u in S}
Q=[(512>>8,1),(256>>8,0),(1024>>8,2)]
def bdim(u):return len(u).bit_length()-1
@lru_cache(maxsize=None)
def maps(U):
    ds=[bdim(u) for u in U]
    X=[(i,j,k) for i,j,k in product(range(3),repeat=3) if i>=ds[0] or j>=ds[1] or k>=ds[2]]
    def flat(v):
        a,b,c=[B[U[i]][v[i]] for i in range(3)]
        return sum(((a>>i)&(b>>j)&(c>>k)&1)<<z for z,(i,j,k) in enumerate(X))
    V={t:flat(t) for t in product(range(8),repeat=3)}
    return V,tuple(set(V.values()))

@lru_cache(maxsize=256)
def two(D1):
    return {x^y for x in D1 for y in D1}
def admits(Q,L,lim):
    if not Q:return True
    D1=set(L)
    if lim>=1 and Q in D1:return True
    if lim>=2 and any(Q^x in D1 for x in L):return True
    if lim>=3:
        D2=two(L)
        if any(Q^x in D2 for x in L):return True
        if lim>=4 and any(Q^x in D2 for x in D2):return True
        if lim>=5 and any(Q^x^y in D2 for x in L for y in D2):return True
    assert lim<=5
    return False

def known_full_ranks(A,T,chosen):
    """Minimum-rank lower bounds obtained by deleting directions of unknown columns/rows."""
    Rs=[]
    for m in range(3):
        a,b=(m+1)%3,(m+2)%3
        R={}
        for q in range(8):
            events=[(t,k) for t,k in zip(T,chosen) if ((t[m]>>8)&q).bit_count()%2]
            P=[t for t in A if ((t[m]>>8)&q).bit_count()%2]+[t for t,k in events]
            R0=[T2(t[b] for t in P if t[a]>>i&1) for i in range(11)]
            U=[t[a] for t,k in events if k==b];V=[t[b] for t,k in events if k==a]
            def annihilator(Z):
                L=[]
                for x in range(1,2048):
                    if any((x&z).bit_count()%2 for z in Z):continue
                    if rank(L+[x])>len(L):L.append(x)
                    if len(L)==11-rank(Z):break
                return L
            AU=annihilator(U) if U else [1<<i for i in range(11)]
            AV=annihilator(V) if V else [1<<i for i in range(11)]
            rows=[T2(R0[i] for i in range(11) if u>>i&1) for u in AU]
            nr=rank([sum(((x&y).bit_count()%2)<<j for j,y in enumerate(AV)) for x in rows])
            R[q]=max(nr,rank(R0)-len(U)-len(V))
        Rs.append(R)
    return [{U:max([0]+[(sum(R[q] for q in P)+len(P)//2-1)//(len(P)//2) for P in S if len(P)>1 and not any((q&r).bit_count()%2 for q,r in product(P,U))]) for U in S} for R in Rs]

def main():
    H=json.loads((D/(N+'_release5_hard_embedding.json')).read_text())
    Af=H['outer_factors'];A=[tuple(v>>8 for v in x) for x in Af]
    for m,(q,i) in enumerate(Q): assert [j for j,t in enumerate(A) if (t[m]&q).bit_count()%2]==[i]
    log=[];dd={}
    for t in range(1,4):
        for chosen in combinations(range(3),t):
            ix=[Q[m][1] for m in chosen]
            old=[x for j,x in enumerate(A) if j not in ix]
            assignments=[]
            for F in product(*(tuple(x for x in range(3) if x!=m) for m in chosen)):
                forced=[[A[i][m] for j,i in zip(F,ix) if j==m] for m in range(3)]
                if not all(rank(w)==len(w) for w in forced):continue
                if not any(all(rank(forced[m]+[a[m] for j,a in zip(P,old) if j==m])==len(forced[m])+P.count(m) for m in range(3)) for P in product(range(3),repeat=len(old))):continue
                Uc=[]
                for U in product(S,repeat=3):
                    if any(any(x not in U[m] for x in forced[m]) for m in range(3)):continue
                    dd0=sum(bdim(u) for u in U)
                    e=sum(any(a[m] not in U[m] for m in range(3)) for a in old)
                    lim=9-t-dd0-e
                    if lim>=0:Uc.append((U,lim))
                assignments.append((F,Uc))
            assert assignments
            opts=[[w for w in range(1,8) if (w&Q[m][0]).bit_count()%2] for m in chosen]
            out=[];tic=time.monotonic()
            for W in product(*opts):
                added=[tuple(w if j==m else A[i][j] for j in range(3)) for m,i,w in zip(chosen,ix,W)]
                oldadded=A+added
                rc=[rank_cut(S,oldadded,m) for m in range(3)]
                addedfull=[tuple((w<<8) if j==m else Af[i][j] for j in range(3)) for m,i,w in zip(chosen,ix,W)]
                Cf=known_full_ranks(Af,addedfull,chosen)
                def bad(F,Uc):
                    R=[]
                    for U,lim in Uc:
                        if max(max(rc[m][U[m]],Cf[m][U[m]]) for m in range(3))>lim:continue
                        key=(outer_word(oldadded),U,lim)
                        if key not in dd:
                            V,L=maps(U);y=T2(V[x] for x in oldadded)
                            dd[key]=admits(y,L,lim)
                        if dd[key]:R.append((U,lim))
                    return R
                ob=[{'assign':F,'deficiencies':bad(F,Uc)} for F,Uc in assignments]
                out.append({'labels':W,'closed':any(not x['deficiencies'] for x in ob),'cases':ob})
            print('singleton modes',chosen,'policies',len(assignments),'closed',sum(x['closed'] for x in out),'/',len(out),'seconds',round(time.monotonic()-tic,1),flush=True)
            log.append({'modes':chosen,'profiles':out})
    (D/(N+'_hard5_rank1_multi_conditional.json')).write_text(json.dumps(log,separators=(',',':'))+'\n')
if __name__=='__main__':main()
