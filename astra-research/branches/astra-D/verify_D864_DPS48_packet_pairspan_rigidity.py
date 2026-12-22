#!/usr/bin/env python3
"""Prove native-only pairspan rank-one loci by partition of contracted matroids."""
from itertools import combinations
from pathlib import Path
import numpy as np
from flint import nmod_mat
import hashlib,json
from verify_D858_fixed_output_dps_tangent import ints
from verify_D823_DPS48_stochastic_rounding_variance import load

def rank(Z,p):
    return nmod_mat(*Z.shape,Z.reshape(-1).tolist(),p).rank()
def matroid_union(XY,anchor,p):
    from collections import deque
    K=[i for i in range(24)if i not in anchor]
    I=[set(),set()]
    def ok(which,inds):
        z=XY[which][list(anchor)+sorted(inds)]
        return rank(z,p)==len(inds)+len(anchor)
    for root in K:
        q=deque([root]);pre={root:None};end=None
        while q and end is None:
            v=q.popleft()
            for a in range(2):
                if v in I[a]:continue
                if ok(a,I[a]|{v}):end=(v,a);break
                for u in sorted(I[a]-pre.keys()):
                    if ok(a,(I[a]-{u})|{v}):
                        pre[u]=(v,a);q.append(u)
        if end is None:
            # Standard exchange-witness subset; this is only *used* after
            # independent exact rank recomputation below.
            return None,sorted(set(pre)|set(anchor))
        v,a=end;I[a].add(v)
        while pre[v] is not None:
            u,a=pre[v];I[a].remove(v);I[a].add(u);v=u
        assert not I[0]&I[1] and ok(0,I[0]) and ok(1,I[1])
    assert I[0]|I[1]==set(K)
    return sorted(I[0]),None
def main():
    K=json.loads(Path('verify-D862-DPS48-exact-24-slot-arc.json').read_text())['moving_labels']
    T=[ints(a)[0][K]for a in zip(*load())]
    p=1009;rng=np.random.default_rng(746864)
    rr=[rank(z,p)for z in T];doc=dict(packet_24=K,prime=p,rank_vector_mod_p=rr,pairs={})
    for a,b in combinations(range(3),2):
        X,Y=T[a],T[b]
        nx=min(12,rr[a]-2);ny=22-nx
        if ny>rr[b]-2:raise ValueError((a,b,nx,ny))
        table=[];bad=[]
        for i,j in combinations(range(24),2):
            R=[k for k in range(24)if k not in (i,j)]
            for trial in range(32):
                rng.shuffle(R);A=R[:nx];B=R[nx:]
                if rank(X[[i,j]+A],p)==nx+2 and rank(Y[[i,j]+B],p)==ny+2:
                    table.append(dict(anchor_pair=[i,j],partition_first=A.copy()));break
            else:
                A,J=matroid_union([X,Y],(i,j),p)
                if A is not None:
                    table.append(dict(anchor_pair=[i,j],partition_first=A))
                else:
                    from flint import fmpz_mat
                    rs=[fmpz_mat(*z[J].shape,z[J].reshape(-1).tolist()).rank()for z in [X,Y]]
                    bad.append(dict(anchor_pair=[i,j],obstruction_subset=J,exact_ranks=rs,
                                    exact_Sylvester_obstruction=rs[0]+rs[1]<len(J)+2))
        print(a,b,nx,ny,len(table),bad[:6],flush=True)
        doc['pairs']['UVW'[a]+'UVW'[b]]=dict(certificates=table,uncertified=bad,first_size=nx,second_size=ny)
    d=json.dumps(doc,indent=2)+'\n';Path('verify-D864-DPS48-packet-pairspan-rigidity.json').write_text(d)
    print(hashlib.sha256(d.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
