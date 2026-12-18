"""Attacks the overlapping edge-pair core with exact bounds and proposals."""
from itertools import product,combinations
from math import comb
from random import Random
from time import perf_counter
from pathlib import Path
import gzip,json,sys
import numpy as np
from flint import nmod_mat
from merge_weighted_pairs_exact import load,read
from scout_one_vertex_pair_kernels import trace_post_e20
from koszul_collision_packet_bounds import koszul,local_tensor,P
from obstruction_collision_packet_ranks import witness
from scout_fixed_packet24_als import factor_data,cp_tensor,proposal
HERE=Path(__file__).resolve().parent

def run(nmax):
    T=trace_post_e20(27);C={5,6};g={i:t for i,(t,s) in enumerate(T) if t[0]=='edge' and set(t[1])==C}
    p=HERE/'49x54x53_m60246_Q_global_marked_drop.txt.gz'
    with gzip.open(p,'rt') as s:load(s);W={j:read(L) for j,L in enumerate(s) if j in g}
    F={r:dict((t[2][0],j) for j,t in g.items() if t[1]==r) for r in ((5,6),(6,5))};res=[];rng=np.random.default_rng(74446);before=perf_counter()
    keys=[('r' if v[0]==6 else 'f')+str(s) for v,s in product(F,range(4))]
    G={q:[F[(5,6) if q[0]=='f' else (6,5)][3*int(q[1])+i] for i in range(3)] for q in keys}
    A=[('f1','f3','r1','r3'),tuple(keys)]
    A.extend(t for s in range(2,min(nmax,8)+1) for t in combinations(keys,s) if {k[0] for k in t}=={'f','r'} and t not in A)
    for it,m in enumerate(A):
        ids=[j for k in m for j in G[k]];V=[W[j] for j in ids];n=len(ids);X=witness(V);T0=local_tensor(V);nums=[]
        if n> X['lower']:
            for a,b,c in ((0,1,2),(1,2,0),(2,0,1)):
                H=T0.transpose(a,b,c);r=H.shape[0]
                for k in (1,2,3):
                    if k>=r-1:continue
                    D=comb(r-1,k)
                    if comb(r,k+1)*H.shape[2]*comb(r,k)*H.shape[1]>300000 or X['lower']>=n:continue
                    Z=koszul(H,k);R=nmod_mat(Z.tolist(),P).rank();s=(R+D-1)//D
                    X['lower']=max(s,X['lower']);nums.append((a,k,Z.shape,R,D))
        found=None;best=None
        if n> X['lower']:
            E=factor_data(V);U=cp_tensor(E);best=1.
            for l in range(n*(5 if it<2 else 1)):
                drop=l%n;eps=[0,0.02,0.08,0.2,0.45][l//n]
                matrices=[np.delete(Y,drop,axis=1) for Y in E]
                for Y in matrices:Y+=eps*np.linalg.norm(Y,axis=0)*rng.normal(size=Y.shape)/np.sqrt(Y.shape[0])
                t,D,z=proposal(U,matrices,2500 if it<2 else 900)
                if t<best:best=t
                if t<1e-10:
                    found=HERE/('d27-edge-both-'+''.join(m)+'-candidate.npz');np.savez(found,tensor=U,a=D[0],b=D[1],c=D[2],relative_residual=t);break
        X|=dict(blocks=m,ids=ids,checks=nums,best_relative_residual=best,numeric_candidate=found.name if found else None);res.append(X)
        print(m,n,X['span_dims'],X['lower'],best,'time',round(perf_counter()-before,1),flush=True)
        (HERE/'d27-bulk-edge-both-ranks.json').write_text(json.dumps(res,indent=2))
if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 4)
