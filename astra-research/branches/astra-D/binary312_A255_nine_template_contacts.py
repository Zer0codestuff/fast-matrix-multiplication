"""Near-template search preserving all W factors of A255."""
import json
from pathlib import Path
from collections import defaultdict,Counter
from itertools import combinations,permutations
from binary312_trade_census import *
from binary312_all_pair_segre import Linear
from binary312_small_rank_packets_complete9_exceptions import support,pmap

def motif_roles():
    q=json.loads(Path('binary312_small_rank_packets_complete9_exceptions_result.json').read_bytes())['abstract_leq8']
    p=json.loads(Path('binary312_small_rank_packets_complete9_template_lifts_result.json').read_bytes())
    R=[]
    for a,b in zip(q,p):
        if not b['pure_nine']:continue
        K=a['kernels'];s=[set(bits(support(v)))for v in K];d=[len(v)for v in K]
        ra=d.index(16);rb=d.index(8);rc=d.index(4)
        assert s[ra]|s[rb]==set(range(9)) and len(s[ra]&s[rb])==1
        e=next(v for v in K[rc]if v.bit_count()==2)
        R.append((b['profile'],s[ra],s[rb],K[rb],set(bits(e))))
    return R
def cards(T,h):
    D=defaultdict(list)
    for i,t in enumerate(T):D[t[h]].append(i)
    return D
def kern(T,h,m):
    L={}
    r=[]
    for i in m:
        z=T[i][h];p=1<<i
        while z:
            q=z.bit_length()-1
            g=L.get(q)
            if g is None:L[q]=(z,p);break
            z^=g[0];p^=g[1]
        else:r.append(p)
    return r
def run():
    A=load_all()[0];assert exact(A)==target
    T=[A[i][2]for i in range(len(A))]
    U=[x for x in cards(A,0).values()if len(x)==4][0]
    Dups=[(i,j)for L in cards(A,2).values()for i,j in combinations(L,2)]
    assert all(not(set(U)&{a,b})for a,b in Dups)
    G=defaultdict(list)
    for a,b in Dups:
        S=sorted(U+[a,b]);z=T[a]
        for j in S:z^=T[j]
        G[z].append((S,a,b))
    candidates=[]
    for i,j,k in combinations(range(len(T)),3):
        q=T[i]^T[j]^T[k];B=G.get(q)
        if B:
            for S,a,b in B:
                Q=set(S)|{i,j,k}
                if len(Q)!=9:continue
                g=kern(A,2,sorted(Q))
                if len(g)==2:
                    candidates.append((tuple(sorted(Q)),a,b))
    print('W-exception-compatible seeds',len(candidates),flush=True)
    M=motif_roles();out=[];near=[]
    for Q,x,y in candidates:
        for i in set(Q)-set(U):
            if i<275:continue
            R=set(U)|{i}
            for h in R:
                V=(set(Q)-R)|{h} 
                Vconst=sorted(j for j in V if j<275);r=len(Linear(A[j][1]for j in Vconst).p)
                if r>2:continue
                for m,rs,vs,K,exc in M:
                    jj=next(iter(rs&vs))
                    # The 4+4 exclusive names can be placed independently, W
                    # depends only on the assigned duplicate endpoint pair.
                    for u in permutations(sorted(R-{h})):
                       Umap=dict(zip(sorted(rs-{jj}),u));Umap[jj]=h
                       if set(Umap[i]for i in exc if i in Umap)-{x,y}:continue
                       for v in permutations(sorted(V-{h})):
                         Wmap={**Umap,**dict(zip(sorted(vs-{jj}),v))}
                         if {Wmap[j]for j in exc}!={x,y}:continue
                         # Any dependency supported entirely on immutables
                         # must already be an actual V relation.
                         clean=[]
                         for k in K[1:]:
                             P=[Wmap[j]for j in bits(k)]
                             if all(j<275 for j in P):
                                 z=0
                                 for j in P:z^=A[j][1]
                                 if z:break
                                 clean.append(P)
                         else:
                             forms=[sum(1<<Wmap[j]for j in bits(k))for k in K[1:]]
                             rec=dict(slots=Q,five_same_U=sorted(R),five_B_rank2=sorted(V),fixed_B=Vconst,rk_fixed_B=r,W_duplicate=[x,y],abstract_profile=m,required_B_kernel_masks=[hex(z)for z in sorted(forms)],template_to_actual=Wmap)
                             out.append(rec)
    O={}
    for q in out:
       key=(tuple(q['five_same_U']),tuple(q['required_B_kernel_masks']))
       O.setdefault(key,q)
    print('compatible with fixed V equality and W',len(O),flush=True)
    Path('binary312_A255_nine_template_contacts_result.json').write_text(json.dumps(dict(four_equal_U=U,candidates_w=len(candidates),candidate_slots=candidates,compatible=list(O.values())),indent=2))
if __name__=='__main__':run()
