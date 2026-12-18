#!/usr/bin/env python3
"""Modular intrinsic structure of the frozen-32 residual cube."""
from pathlib import Path
import itertools,json,sys
from collections import Counter
import os
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent))
from lift_core import *
from find_rank3_completion import system,solve
from mod8_family_obstruction import kernel

def mat(rows):
    return [sum((v&1)<<j for j,v in enumerate(y)) for y in rows]
def mat_trans(R,n=8):
    return [sum(((v>>j)&1)<<i for i,v in enumerate(R)) for j in range(n)]
def rank(R):return len(system(R))
def mapx(R,x):return sum(((x&v).bit_count()%2)<<j for j,v in enumerate(R))
def mix(R,x):return xor_words(R[i] for i in bits(x))
def slices(T,m):
    r=[]
    for a in range(8):
        x=[]
        for i,j in itertools.product(range(8),repeat=2):
            v=[a,i,j] if m==0 else [i,a,j] if m==1 else [i,j,a]
            x.append(T[(v[0]*8+v[1])*8+v[2]]&1)
        r.append(mat([x[8*j:8*j+8] for j in range(8)]))
    return r
def choose_comb(S,u):return [xor_words(S[j][k] for j in bits(u)) for k in range(8)]
def mul(T,a,b):
    s=[xor_words(T[(i*8+j)*8+k]&1 for i in bits(a) for j in bits(b)) for k in range(8)]
    return sum(x<<j for j,x in enumerate(s))
def unitalize(T,modes):
    u,v=[next((x for x in range(1,256) if rank(choose_comb(S,x))==8),None) for S in modes[:2]]
    if not u or not v:return {'unitalizable_over_F2':False}
    L=system([mul(T,u,1<<j) for j in range(8)]);R=system([mul(T,1<<i,v) for i in range(8)])
    Ld=[solve(L,1<<i) for i in range(8)];Rd=[solve(R,1<<i) for i in range(8)]
    mv=lambda a,b:mul(T,mix(Rd,a),mix(Ld,b))
    unity=mul(T,u,v);assert all(mv(unity,1<<i)==mv(1<<i,unity)==1<<i for i in range(8))
    fails=[];cf=[]
    for i,j,k in itertools.product(range(8),repeat=3):
        a,b,c=1<<i,1<<j,1<<k
        z=mv(mv(a,b),c)^mv(a,mv(b,c))
        if z:fails.append((i,j,k,z))
    for i,j in itertools.combinations(range(8),2):
        z=mv(1<<i,1<<j)^mv(1<<j,1<<i)
        if z:cf.append((i,j,z))
    return {'unitalizable_over_F2':True,'identity_slices':[u,v],'unity':unity,'nonassociation_count':len(fails),'nonassociation_example':fails[0] if fails else None,'noncommutation_count':len(cf)}
def centroid(T):
    cols=[]
    for m in range(3):
        for i,j in itertools.product(range(8),repeat=2):
            z=0
            for a,b in itertools.product(range(8),repeat=2):
                v=[j,a,b] if m==0 else [a,j,b] if m==1 else [a,b,j]
                k=(v[0]*8+v[1])*8+v[2]
                if not T[k]&1:continue
                v[m]=i
                h=(v[0]*8+v[1])*8+v[2]
                # First set A−B, second B−C.
                if m<2:z^=1<<h
                if m>0:z^=1<<(h+512)
            cols.append(z)
    K=kernel(cols)
    I=sum(1<<(64*m+8*i+i) for m in range(3) for i in range(8))
    assert xor_words(cols[t] for t in bits(I))==0
    return {'centroid_dimension_F2':len(K),'endomorphism_basis_masks':[hex(x) for x in K]}
def koszul(S,p):
    A=[tuple(x) for x in itertools.combinations(range(8),p)]
    B={tuple(x):i for i,x in enumerate(itertools.combinations(range(8),p+1))}
    C=[]
    for v in A:
        for i in range(8):
            col=0
            for a in range(8):
                if a not in v:
                    m=B[tuple(sorted((*v,a)))]
                    col ^= S[a][i]<<(8*m)
            C.append(col)
    r=rank(C)
    import math
    n=math.comb(7,p)
    return r,n,(r+n-1)//n
if __name__=='__main__':
    for name in sys.argv[1:] or ['4x4x4_48_201','4x4x4_48_canonical']:
        D0=json.loads((D/(name+'_residual_8cube.json')).read_text());T=D0['residual']
        S=[slices(T,m) for m in range(3)]
        data={'name':name,'slice_ranks_F2':[dict(sorted(Counter(rank(choose_comb(U,x)) for x in range(1,256)).items())) for U in S],
              'koszul_rank_divisor_lower':[[koszul(U,p) for p in (1,2,3,4,5,6)] for U in S],
              'unitalization':unitalize(T,S),'centroid':centroid(T)}
        print(data,flush=True)
        (D/(name+'_residual_structure.json')).write_text(json.dumps(data,indent=2)+'\n')
