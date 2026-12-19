"""Iterate exact paired-factor annihilator transport over the full nonlinear assigned-factor fiber."""
from pathlib import Path
from itertools import product
import argparse,json,math,collections,time
from fractions import Fraction as F
from fmm_a293_full_fixed_axis_binary_factor_fiber import bits,basis_int
from fmm_a270_same_factor_simultaneous_semisimple import null_columns,tensor
from fmm_a06_quotient_flip import Elim
from fmm_a281_fixed_axis_exact_subspace_tomography import pivots,intersect


def mul(W,v):return [sum(a*b for a,b in zip(w,v)) for w in zip(*W)]
def dic(v):return {i:x for i,x in enumerate(v) if x}

def add(E,d):
 z,c=E.reduce(d)
 if not z:return False
 j=min(z);g=F(1,z[j]);E.hist[j]=({i:g*x for i,x in z.items()},{});return True

def main():
 p=argparse.ArgumentParser();p.add_argument('tomo',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=125);a=p.parse_args();Z=json.loads(a.tomo.read_bytes());T=json.loads(Path(Z['source']).read_bytes());R=T['m'];L=R-275;keys=[c['mode'] for c in Z['factor_subspace_bounds']]+[Z['fixed_axis']];A=[T[k][275:] for k in keys];dims=[len(v[0]) for v in A];start=time.monotonic()
 H=Z['factor_subspace_bounds'];assert any(all(r['basis'] is not None for r in C['slots']) for C in H), 'need one-sided coverage for projection argument';BB=[basis_int(A[q]) for q in range(3)];K=[pivots(A[q],65521) for q in range(3)];
 B=[];notes=[]
 for q in range(2):B.append([[list(map(F,v)) for v in (r['basis'] if r['basis'] is not None else BB[q])] for r in H[q]['slots']])
 # Individual projections to K are injective on the corresponding Q-modal spans.
 for q in range(3):assert len(K[q])==len(BB[q])
 C=[ [F(v[i]) for i in K[2]] for v in A[2]];sweeps=0
 while time.monotonic()-start<a.seconds:
    changed=0
    for k in range(2):
       W=[[[v[i] for i in K[k]] for v in b] for b in B[k]];D=[[tensor(v,C[s]) for v in b] for s,b in enumerate(W)];N0=[];reductions=[];Same=[]
       for s in range(L):
          E=Elim([])
          for r in range(L):
             if r==s:continue
             for d in D[r]:add(E,d)
          Y=[E.reduce(w)[0] for w in D[s]];old=E.reduce(tensor([F(A[k][s][i]) for i in K[k]],C[s]))[0]
          d0=len(B[k][s]);
          if old:
             assert not E.reduce(old)[0] or old
             b0=[[F(t) for t in A[1-k][s]]]
             V=B[1-k][s];J=intersect(V,b0,s);assert len(J)==1;Same.append((s,J))
             G,W0=null_columns(Y+[old]);d=len(W0)
             N0.append([mul(B[k][s],[c.get(i,0) for i in range(d0)]) for c in W0]);
          else:
             G,W0=null_columns(Y);N0.append([mul(B[k][s],[c.get(i,0) for i in range(d0)]) for c in W0]);d=len(W0)
          assert d and d<=d0 and all(any(v) for v in N0[-1]);
          if d!=d0 or (old and len(B[1-k][s])>1):reductions.append(dict(slot=s+275,quotient_old_nonzero=bool(old),this_prior=d0,this_after=d,other_prior=len(B[1-k][s]),other_after=1 if old else len(B[1-k][s]),other_span_rank=len(E.hist)))
       for s,b in Same:
          if len(B[1-k][s])>1:B[1-k][s]=b;changed+=1
       for s,b in enumerate(N0):
          if len(b)<len(B[k][s]):B[k][s]=b;changed+=1
       d0=dict(active_axis=keys[k],sweep=sweeps,reductions=reductions,histograms=[dict(collections.Counter(map(len,b))) for b in B]);notes.append(d0);print(dict(axis=keys[2],side=keys[k],sweep=sweeps,changed=changed,histogram=d0['histograms'],elapsed=time.monotonic()-start),flush=True)
    sweeps+=1
    if not changed:break
 for k,x in enumerate(H):
    for r in x['slots']:
       b=B[k][r['slot']-275];r.update(dimension=len(b),basis=[[str(t) for t in v] for v in b])
    x['histogram']=dict(collections.Counter(map(len,B[k])))
 Z['transport']=dict(source=str(a.tomo),sweeps=sweeps,communications=notes,all_stable=bool(not changed),scope='Exact Q singleton pair-quotient transport: project C⊗E_s away from the sum of all other slot-pair spaces. Nonzero original projected atom forces the opposite unknown factor into its original line, and the varying factor into the preimage of that same quotient line; zero original projected atom forces the varying factor into the quotient kernel. Bounds propagated in both directions. Applies to any assigned-factor exact solution, not just affine/ternary.')
 print(dict(axis=keys[-1],affine_bound=sum(len(u)*len(v) for u,v in zip(*B)),elapsed=time.monotonic()-start),flush=True)
 with a.out.open('x') as q:json.dump(Z,q,separators=(',',':'));q.write('\n')
if __name__=='__main__':main()
