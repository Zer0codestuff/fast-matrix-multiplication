"""Independent F2 scan for pure one-helper additivity via two independent modal extensions."""
from pathlib import Path
import argparse,json,collections,numpy as np
from flint import nmod_mat
from fmm_a308_packet19_quotient_rankone_dictionary import basis,red
from fmm_a293_full_fixed_axis_binary_factor_fiber import bits

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args();Z=json.loads(a.source.read_bytes());T=json.loads(Path(Z['source']).read_bytes());R=T['m'];P=Z['packet'];Q=[];E=[]
 for k in 'uvw':
    V=[bits(T[k][i]) for i in P];J=basis(V);assert len(J)==nmod_mat([T[k][i] for i in P],2).rank();E.append(J)
 C=collections.Counter();ex=[];D=[]
 for r in range(R):
    if r in P:continue
    w=[red(J,bits(T[k][r])) for k,J in zip('uvw',E)];n0=sum(bool(x)for x in w);C[n0]+=1
    if n0>=2:D.append(dict(slot=r,extended_axes=[k for k,x in zip('uvw',w)if x],quotient_nonzero={k:hex(x)for k,x in zip('uvw',w)if x}));
    else:ex.append(dict(slot=r,extended_axes=[k for k,x in zip('uvw',w)if x],dimension=[len(J)+int(bool(x))for J,x in zip(E,w)]));
 print(dict(total=R-len(P),packet=list(P),axes=C,exceptional=ex),flush=True)
 with a.out.open('x') as q:json.dump(dict(source=Z['source'],packet=P,local_rank=19,examined=R-len(P),fixed_count=len(D),other=ex,excluded=D,proof='If the added dyad has factors outside the old tensor spans in two distinct modes i,j, any full decomposition has a term crossing the old i-span. Project i onto the old span killing that term, and j onto its old span killing the added factor. These projections preserve the old tensor and remove at least one decomposition term. Therefore rank(T+helper)>=rank(T)+1. Uses exact binary span quotients; integer inequality follows by reduction modulo 2.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
