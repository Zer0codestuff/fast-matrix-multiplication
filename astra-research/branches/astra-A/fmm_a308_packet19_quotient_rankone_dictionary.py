"""Rank-one dyad quotient geometry of A299's 19-product packet, aiming for an 18-dimensional span."""
from pathlib import Path
from itertools import product
import argparse,json,math,collections,time,numpy as np
from fmm_a281_fixed_axis_exact_subspace_tomography import pivots
from fmm_a293_full_fixed_axis_binary_factor_fiber import bits,flat
from fmm_a288_independent_binary_pair_fiber_audit import inds

def basis(V):
 J={}
 for w in V:
    x=red(J,w)
    if x:J[(x&-x).bit_length()-1]=x
 return J

def red(J,x):
 for i,v in J.items():
    if x>>i&1:x^=v
 return x

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args();Z=json.loads(a.source.read_bytes());T=json.loads(Path(Z['source']).read_bytes());R=T['m'];S=max(Z['pair_packets']['steps'][0]['groups'],key=len);A=[np.array([T[k][i] for i in S],dtype=np.int64) for k in 'uvw'];K=[pivots(v,2) for v in A];D=list(map(len,K));assert D==[7,14,8];F=[v[:,j] for v,j in zip(A,K)];u,v,w=[[bits(q) for q in x] for x in F];Y=[flat(x,z,D[2]) for x,z in zip(u,w)];C=[0]*D[1];
 for y,w0 in zip(Y,v):
    for i in inds(w0):C[i]^=y
 J=basis(C);assert len(J)==D[1];H=collections.defaultdict(list);start=time.monotonic()
 for a0,b in product(range(1,1<<D[0]),range(1,1<<D[2])):
    w=flat(a0,b,D[2]);z=red(J,w);H[z].append(w)
 O=collections.Counter(map(len,H.values()));currentQ=sorted(set(red(J,y) for y in Y));rankQ=len(basis(currentQ));assert rankQ==5
 Q=[dict(q=hex(q),multiplicity=len(y),fiber_rank=len(basis(y)),rank1_dyads=list(map(hex,y))) for q,y in sorted(H.items(),key=lambda z:-len(z[1])) if len(y)>1 or q==0]
 print(dict(dims=D,num_quotient_fibers=len(H),counts=O,zero_mult=len(H[0]),zero_rank=len(basis(H[0])),known_quotient_rank=rankQ,old_projected_slots=[(hex(q),len(H[q])) for q in currentQ],elapsed=time.monotonic()-start),flush=True)
 with a.out.open('x') as q:json.dump(dict(source=Z['source'],packet_source=str(a.source),packet=S,dims=D,raw_pivots=K,quotient_distinct=len(H),multiplicity_histogram=O,nontrivial_fibers=Q,known_slot_quotient=list(map(hex,currentQ)),quotient_rank_witness=rankQ,image_rows=list(map(hex,C)),quotient_pivots=[[i,hex(v)] for i,v in J.items()],scope='All 127×255 rank-one dyads in the two compact varying modes over F2. Rank ≤18 iff some quotient subspace of dimension ≤4 has full dictionary lift span containing the 14-dimensional V flattening image.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
