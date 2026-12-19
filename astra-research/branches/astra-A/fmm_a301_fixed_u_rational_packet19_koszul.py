"""Koszul rank certificates or rank slack of the exact 19-term fixed-U transport packet."""
from pathlib import Path
from itertools import combinations
import argparse,json,math,time,numpy as np
from flint import nmod_mat,fmpq_mat
from fmm_a281_fixed_axis_exact_subspace_tomography import pivots

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args();Z=json.loads(a.source.read_bytes());T=json.loads(Path(Z['source']).read_bytes());R=T['m'];S=max(Z['pair_packets']['steps'][0]['groups'],key=len);A=[np.array([T[k][i] for i in S],dtype=np.int64) for k in 'uvw'];dims=[fmpq_mat(v.tolist()).rank() for v in A];P=65521;K=[pivots(v,P) for v in A];assert list(map(len,K))==dims;F=[v[:,j] for v,j in zip(A,K)];C=np.einsum('ri,rj,rk->ijk',*F,optimize=False);result=[]
 for k in range(3):
    n=dims[k];
    for i,j in [((k+1)%3,(k+2)%3),((k+2)%3,(k+1)%3)]:
     for m in range(1,n):
        d=math.comb(n-1,m);r=math.comb(n,m+1)*dims[j];c=math.comb(n,m)*dims[i]
        if r*c>1_800_000 or (min(r,c)+d-1)//d<16:continue
        B=list(combinations(range(n),m));D={v:i for i,v in enumerate(combinations(range(n),m+1))};M=np.zeros((r,c),dtype=np.int64);A0=np.transpose(C,[k,i,j]);
        for b,u in enumerate(B):
           c0=b*dims[i]
           for s in range(n):
              if s in u:continue
              g=D[tuple(sorted(u+(s,)))];r0=g*dims[j];M[r0:r0+dims[j],c0:c0+dims[i]]+=(-1)**sum(q<s for q in u)*A0[s].T
        Q={str(p0):nmod_mat(M.tolist(),p0).rank()for p0 in (2,3,65521)}; lb=(max(Q.values())+d-1)//d;print(dict(axis='uvw'[k],src='uvw'[i],p=m,shape=[r,c],prime_ranks=Q,lower=lb),flush=True);result.append(dict(wedge_axis=k,input_axis=i,wedge_degree=m,dimensions=[r,c],rank1_per_term=d,prime_ranks=Q,rational_rank_lower=lb));
 with a.out.open('x') as q:json.dump(dict(source=Z['source'],packet_source=str(a.source),packet=S,dimensions=dims,compact_raw_indices=K,checks=result,max_local_rational_rank_lower=max(v['rational_rank_lower'] for v in result)),q,indent=2);q.write('\n')
if __name__=='__main__':main()
