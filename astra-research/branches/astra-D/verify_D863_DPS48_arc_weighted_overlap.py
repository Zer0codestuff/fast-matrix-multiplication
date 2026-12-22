#!/usr/bin/env python3
"""Global support obstruction using monomial cross-products of the rational arc."""
from itertools import product,combinations
from math import comb
from pathlib import Path
import numpy as np
import hashlib,json
from verify_D858_fixed_output_dps_tangent import ints
from verify_D823_DPS48_stochastic_rounding_variance import load

def matrix():
    j=json.loads(Path('verify-D858-fixed-output-dps-jets.json').read_text())['jet_coefficients']
    Z=np.zeros((3,48,32),dtype=np.int64)
    for k in range(2):
        for i,x in j[k]['entries']:Z[k+1].reshape(-1)[i]=x
    (U,du),(V,dv),_=map(ints,zip(*load()))
    Z[0]=np.column_stack((U,V));Z[2]+=Z[1];Z[1]+=Z[0]
    A=Z[:,:,:16].reshape(3,48,4,4); B=Z[:,:,16:].reshape(3,48,4,4)
    C=np.zeros((5,48,48,16),dtype=np.int64)
    for i,h in product(range(3),repeat=2): C[i+h]+=np.einsum('iab,jbc->ijac',A[i],B[h]).reshape(48,48,16)
    S=np.zeros_like(C)
    for i in range(5):
        for h in range(i+1):S[h]+=(-1)**(i-h)*comb(i,h)*C[i]
    E={}
    for i,k in product(range(48),repeat=2):
        orig=C[0,i,k];a=S[:,i,k,:]
        if not np.any(orig):assert not np.any(a);continue
        support=np.flatnonzero(np.any(a!=0,axis=1));assert len(support)==1
        g=int(support[0]);assert g in (1,2,3) and np.array_equal(a[g],orig)
        E[i,k]=g-2
    return E

def conflict_components(E):
    from collections import Counter
    S=[set()for _ in range(48)];counts=Counter()
    for i,j in combinations(range(48),2):
        if (i,j) not in E or (j,i) not in E:continue
        d=E[i,j]+E[j,i]
        counts[d]+=1
        if d:
            assert abs(d)==1
            S[i].add(j);S[j].add(i)
    assert counts=={-1:36,0:456,1:36}
    remain=set(range(48));parts=[]
    while remain:
        i=min(remain);right=S[i];assert len(right)==3
        v=min(right);left=S[v];assert len(left)==3 and not left&right
        assert all(S[j]==right for j in left)
        assert all(S[j]==left for j in right)
        remain-=left|right;parts.append([sorted(left),sorted(right)])
    assert len(parts)==8
    return parts

def fixed_projective_output_global():
    from flint import nmod_mat
    from verify_D847_dps_entangling_minimax import rank
    (_, _),(_, _),(W,_)=map(ints,zip(*load()))
    one=[w.reshape(4,4)for w in W if rank(w.reshape(4,4).tolist())==1]
    assert len(one)==32
    result=[]
    for side in ('left','right'):
        out=[]
        for w in one:
            Z=[]
            for a,b in product(range(4),repeat=2):
                X=np.zeros((4,4),dtype=np.int64);X[a,b]=1
                Z.append(((X@w)if side=='left' else (w@X)).reshape(-1))
            C=np.column_stack(Z);z=w.reshape(-1);i=int(np.flatnonzero(z)[0])
            out.extend((C*z[i]-z[:,None]*C[i]).tolist())
        k=nmod_mat(len(out),16,[v for r in out for v in r],1009).rank()
        assert k==15
        result.append(dict(side=side,global_linear_condition_rank_mod1009=k))
    return result

def main():
    E=matrix()
    parts=conflict_components(E)
    labels=set(json.loads(Path('verify-D862-DPS48-exact-24-slot-arc.json').read_text())['frozen'])
    assert all(len(labels&set(a+b))==3 and (set(a)<=labels or set(b)<=labels) for a,b in parts)
    out=dict(directed_nonzero_cross_products=len(E),coefficient_comparisons=5*48**2*16,
             exponent_histo={str(q):sum(w==q for w in E.values())for q in (-1,0,1)},
             independent_set_bound=24,disjoint_K33_conflicts=parts,
             pointwise_projective_W_stabilizer=fixed_projective_output_global())
    d=json.dumps(out,indent=2)+'\n';Path('verify-D863-DPS48-arc-weighted-overlap.json').write_text(d)
    print(hashlib.sha256(d.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
