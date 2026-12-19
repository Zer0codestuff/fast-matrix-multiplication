"""Global direct-sum pair components and independent packet transport for whole assigned-factor fibers."""
from pathlib import Path
from itertools import product
import argparse,json,math,collections,time
from fractions import Fraction as F
from fmm_a293_full_fixed_axis_binary_factor_fiber import bits,basis_int
from fmm_a270_same_factor_simultaneous_semisimple import null_columns,tensor
from fmm_a06_quotient_flip import Elim
from fmm_a281_fixed_axis_exact_subspace_tomography import pivots,intersect
from fmm_a298_exact_pair_quotient_factor_transport import mul,add


def main():
 p=argparse.ArgumentParser();p.add_argument('tomo',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=125);a=p.parse_args();Z=json.loads(a.tomo.read_bytes());T=json.loads(Path(Z['source']).read_bytes());R=T['m'];L=R-275;keys=[c['mode'] for c in Z['factor_subspace_bounds']]+[Z['fixed_axis']];A=[T[k][275:] for k in keys];dims=[len(v[0]) for v in A];start=time.monotonic()
 H=Z['factor_subspace_bounds'];coverage={k:{i for w in Z['witnesses'] for i in w['support']} for k in keys[:2]};
 for w in Z.get('stacked_witnesses',[]):coverage[w['updated']['mode']].update(w['support']);
 assert any(len(S)==L for S in coverage.values())
 BB=[basis_int(A[q]) for q in range(3)];K=[pivots(A[q],65521) for q in range(3)];
 B=[];notes=[]
 for q in range(2):B.append([[list(map(F,v)) for v in (r['basis'] if r['basis'] is not None else BB[q])] for r in H[q]['slots']])
 # Individual projections to K are injective on the corresponding Q-modal spans.
 for q in range(3):assert len(K[q])==len(BB[q])
 C=[ [F(v[i]) for i in K[2]] for v in A[2]];sweeps=0
 while time.monotonic()-start<a.seconds:
    changed=0
    for k in range(2):
       W=[[[v[i] for i in K[k]] for v in b] for b in B[k]];D=[[tensor(v,C[s]) for v in b] for s,b in enumerate(W)];F0=[(s,x) for s,b in enumerate(D) for x in b];G=[{s} for s in range(L)];
       _,N=null_columns([w for s,w in F0]);
       for J in N:
          C0={F0[r][0] for r in J};V=set().union(*(s for s in G if s&C0));G=[s for s in G if not s&C0]+[V]
       out=[]
       for S in G:
          if len(S)==1:continue # singleton already considered by previous method
          V=[list(map(F,A[1-k][s])) for s in sorted(S)];
          if not S<=coverage[keys[k]] and len(basis_int(V))!=len(S):continue
          BV=basis_int(V)
          for r in sorted(S):
             E=intersect(B[1-k][r],BV,r);d0=len(B[1-k][r]);d=len(E)
             if d<d0:B[1-k][r]=E;changed+=1;out.append([r+275,d0,d]);
       row=dict(projection_axis=keys[k],sweep=sweeps,groups=[sorted(s+275 for s in q) for q in G],atom_columns=len(F0),atom_nullity=len(N),component_transport=out,histograms=[dict(collections.Counter(map(len,b))) for b in B]);notes.append(row);print(dict(axis=keys[2],side=keys[k],sweep=sweeps,changed=changed,nontrivial=[len(g) for g in G if len(g)>1],hist=row['histograms'],elapsed=time.monotonic()-start),flush=True)
    sweeps+=1
    if not changed:break
 for k,x in enumerate(H):
    for r in x['slots']:
       b=B[k][r['slot']-275];r.update(dimension=len(b),basis=[[str(t) for t in v] for v in b])
    x['histogram']=dict(collections.Counter(map(len,B[k])))
 Z['pair_packets']=dict(source=str(a.tomo),sweeps=sweeps,steps=notes,all_stable=bool(not changed),scope='Direct-sum pair-space components verified by full exact nullspace. A component only transports when all its actual active pairs are independent by corresponding stack coverage, or the component tensor flattening already has rank equal to its slot count (old opposite factors independent and original pair projection independent).')
 print(dict(axis=keys[-1],affine_bound=sum(len(u)*len(v) for u,v in zip(*B)),elapsed=time.monotonic()-start),flush=True)
 with a.out.open('x') as q:json.dump(Z,q,separators=(',',':'));q.write('\n')
if __name__=='__main__':main()
