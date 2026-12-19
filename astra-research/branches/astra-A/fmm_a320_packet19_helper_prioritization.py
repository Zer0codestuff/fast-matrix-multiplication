"""One-helper geometries outside the rigid nineteen-product packet."""
from pathlib import Path
from itertools import product
import argparse,json,collections,numpy as np
from flint import fmpq_mat
from fmm_a270_same_factor_simultaneous_semisimple import F
from fmm_a06_quotient_flip import Elim
from fmm_a281_fixed_axis_exact_subspace_tomography import pivots
from fmm_a293_full_fixed_axis_binary_factor_fiber import bits,flat
from fmm_a308_packet19_quotient_rankone_dictionary import basis,red
from fmm_a288_independent_binary_pair_fiber_audit import inds

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args();Z=json.loads(a.source.read_bytes());T=json.loads(Path(Z['source']).read_bytes());R=T['m'];P=Z['packet'];Q=[];E=[];F0=[]
 for k in 'uvw':
    V=[{i:F(v) for i,v in enumerate(T[k][r]) if v} for r in P];J=Elim([])
    for w in V:
       w,c=J.reduce(w); 
       if w:
        i=min(w);J.hist[i]=({j:t/w[i] for j,t in w.items()},{});
    E.append(J)
 V0=[r for r in range(R) if r not in P];count=collections.Counter();limits=[]
 for r in V0:
    inn=[not J.reduce({i:F(v) for i,v in enumerate(T[k][r]) if v})[0] for k,J in zip('uvw',E)];dims=[d+int(not h)for d,h in zip(Z['dims'],inn)];count[tuple(dims)]+=1
    if dims[0]*dims[2]>64:continue
    A=[np.array([T[k][i] for i in P+[r]],dtype=np.int64) for k in 'uvw'];U=[pivots(x,2) for x in A];B=[x[:,i] for x,i in zip(A,U)];
    if list(map(len,U))!=dims:continue
    m,s,n=dims;Y=[0]*s
    for u,v,w in zip(*[[bits(x)for x in q] for q in B]):
       for i in inds(v):Y[i]^=flat(u,w,n)
    # All rank-one matrices in S are obtained via the 2^s combinations of its slices; dictionary enumeration unnecessary here.
    O=[];J=basis(Y);assert len(J)==s;D=[0]
    for u in Y:D.extend([v^u for v in D]);
    for u in D[1:]:
       S=[(u>>(i*n))&((1<<n)-1) for i in range(m)];W={v for v in S if v};
       if len(W)==1:O.append(u)
    s0=len(basis(O));h=s+4-s0
    y=flat(bits(B[0][-1]),bits(B[2][-1]),n);dims0=[len(pivots(x[:-1],2)) for x in A];entry=dict(helper=r,modal_dims=dims,inside_original_axes=inn,zero_fiber_rank=s0,zero_fiber_count=len(O),needed_mod_zero_for_q4=h,compact_raw_indices=U,image_rows=list(map(hex,Y)),helper_compact_dyad=hex(y),help_supports=[list(map(int,np.flatnonzero(A0[-1]))) for A0 in A]);Q.append(entry)
 print('modal census',dict(count),flush=True)
 print('candidates',len(Q),'zero_fiber profiles',Counter0:=collections.Counter((tuple(x['modal_dims']),x['zero_fiber_rank']) for x in Q),flush=True)
 for x in sorted(Q,key=lambda x:(x['needed_mod_zero_for_q4'],sum(x['modal_dims']),sum(map(len,x['help_supports']))))[:15]:print({k:v for k,v in x.items()if k in ('helper','modal_dims','inside_original_axes','zero_fiber_rank','zero_fiber_count','needed_mod_zero_for_q4')},flush=True)
 with a.out.open('x') as q:json.dump(dict(source=Z['source'],packet_source=str(a.source),packet=P,modal_geometry=[list(k)+[v] for k,v in count.items()],candidates=Q,scope='One-helper enlargement candidates of the certified rank19 packet. Counts and rank-one fibers exact over F2; no rank implication asserted. Dictionaries retained only when U×W compact dyads fit in 64 bits.'),q,separators=(',',':'));q.write('\n')
if __name__=='__main__':main()
