"""Locate all possible pair-column dependence of the nonlinear assigned-factor fiber after quotient by anchors."""
from pathlib import Path
from itertools import product
import argparse,json,time,math
from fractions import Fraction as F
from flint import nmod_mat,fmpz_mat
import numpy as np
from fmm_a06_quotient_flip import Elim
from fmm_a270_same_factor_simultaneous_semisimple import null_columns,tensor
from fmm_a281_fixed_axis_exact_subspace_tomography import pivots


def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args();Z=json.loads(a.source.read_bytes());T=json.loads(Path(Z['source']).read_bytes());R=T['m'];L=R-275;V=Z['variable_axes'];P=65521;B=[{k:Z['ambient_dyad_bases'][r][V.index(k)] if k in V else [T[k][r+275]] for k in 'uvw'} for r in range(L)];N=[];t0=time.monotonic()
 for k in range(3):
    ax='uvw';i,j=ax[(k+1)%3],ax[(k+2)%3];W=[tensor([F(v) for v in x],[F(v) for v in y]) for x,y in zip(T[i][:275],T[j][:275])];E=Elim(W);R0=[];I0=[]
    for r in range(L):
       for p0,q0 in product(range(len(B[r][i])),range(len(B[r][j]))):
          R0.append(E.reduce(tensor([F(x) for x in B[r][i][p0]],[F(y) for y in B[r][j][q0]]))[0]);I0.append((r+275,p0,q0))
    _,J=null_columns(R0);G=[{r+275} for r in range(L)];
    for z in J:
       T0={I0[k][0] for k in z};U=set().union(*(q for q in G if q&T0));G=[q for q in G if not q&T0]+[U]
    O=[]
    for g in sorted(G,key=lambda v:(-len(v),min(v))):
       ids=[i for i,(r,p,q) in enumerate(I0) if r in g];I=set(ids);D0=[z for z in J if set(z)<=I];O.append(dict(slots=sorted(g),ambient_atoms=len(ids),dyad_span_rank=len(ids)-len(D0),relations=[[[I0[k],str(x)] for k,x in sorted(z.items())] for z in D0]));
    N.append(dict(projection=i+j,atom_columns=len(I0),rank=len(I0)-len(J),relation_dimension=len(J),group_components=O));print(dict(projection=i+j,atoms=len(I0),nullity=len(J),components=[(len(v['slots']),v['ambient_atoms']-v['dyad_span_rank']) for v in O[:15]],elapsed=time.monotonic()-t0),flush=True)
 with a.out.open('x') as q:json.dump(dict(source=Z['source'],dyad_fiber=str(a.source),projection_components=N,scope='Exact Q span quotient by all 275 fixed anchor pair-columns. Decomposition into components containing any possible pair-dependence on the 38 variable columns. Rank-one and shared-tensor equations not used in this localization.'),q,separators=(',',':'));q.write('\n')
if __name__=='__main__':main()
