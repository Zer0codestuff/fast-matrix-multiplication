"""Reconstruct and verify the full dirty-only characteristic-zero kernel."""
from collections import defaultdict,Counter
from fractions import Fraction as Q
from pathlib import Path
from itertools import product,combinations
import json
from verify_tensor import read
from invariant_gauge import val3
from packet_18_exact_segre_locus import reconstruct

def add(D,lists,w=Q(1)):
    for ((a,x),(b,y),(c,z)) in product(*lists):D[a,b,c]+=x*y*z*w
def fmt(m):return [(i,str(v)) for i,v in m if v]
def main():
    sh,T,_,_,sha=read(Path('FMM-D13-313-35-dirty-scheme.json'))
    U=[[list(f) if j<2 else [(i,w*t) for i,t in f] for j,f in enumerate(F)] for w,*F in T]
    W=json.load(open('packet_313_sparse_jacobian_dirty_rank_result.json'))
    p=W['prime'];O=[]
    for j,S in enumerate(W['kernel']):
        F={}
        for (i,k,z),q in S:
            v=reconstruct(q,p);assert v is not None,((i,k,z),q)
            F.setdefault((i,k),[]).append((z,Q(v)))
        H=defaultdict(Q)
        for (i,k),us in F.items():
            fs=U[i].copy();fs[k]=us;add(H,fs)
        assert not any(H.values()),[(k,v) for k,v in H.items() if v][:10]
        # Quadratic tensor is the RHS for finding second-order corrections; not
        # affirming liftability solely from the homogeneous first derivative.
        R=defaultdict(Q)
        for i in sorted({i for i,k in F}):
            for a,b in combinations(range(3),2):
                if (i,a) not in F or (i,b) not in F:continue
                fs=U[i].copy();fs[a]=F[i,a];fs[b]=F[i,b];add(R,fs)
        D={z:str(v) for z,v in R.items() if v}
        row=dict(direction=j,support=[[i,k,len(f)] for (i,k),f in F.items()],
                 exact=True,derivative_nonzeros=sum(bool(v) for v in H.values()),
                 quadratic_nonzeros=len(D),factors=[(i,k,fmt(f)) for (i,k),f in F.items()],
                 quadratic_rhs=[[a,b,c,v] for (a,b,c),v in D.items()])
        print({k:v for k,v in row.items() if k not in ('factors','quadratic_rhs')},flush=True);O.append(row)
    dirty=[i for i,(w,*F) in enumerate(T) if val3(w)<0]
    pairs=[]
    for i,j in combinations(dirty,2):
        for k in range(3):
            a,b=dict(U[i][k]),dict(U[j][k])
            if a.keys()==b.keys():
                q=next(iter(a));r=Q(a[q],b[q]) if isinstance(a[q],int) and isinstance(b[q],int) else a[q]/b[q]
                if all(a[t]==r*b[t] for t in a):pairs.append([i,j,k,str(r)])
    Path('packet_313_sparse_jacobian_dirty_exact_result.json').write_text(json.dumps(dict(sha=sha,exact_rank=W['rank'],exact_nullity=W['nullity'],standard_flip_pairs=pairs,directions=O),indent=2)+'\n')
    print('ordinary flip pairs',pairs,flush=True)
if __name__=='__main__':main()
