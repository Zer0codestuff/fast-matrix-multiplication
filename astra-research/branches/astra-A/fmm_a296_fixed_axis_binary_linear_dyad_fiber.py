"""Eliminate all compact F2 Brent equations in stacked-tomography dyad coordinates."""
from pathlib import Path
from itertools import product
import argparse,json,math,time,collections
from fmm_a293_full_fixed_axis_binary_factor_fiber import bits,basis_int,flat
from fmm_a288_independent_binary_pair_fiber_audit import inds

def main():
 p=argparse.ArgumentParser();p.add_argument('tomo',type=Path);p.add_argument('out',type=Path);a=p.parse_args();Z=json.loads(a.tomo.read_bytes());T=json.loads(Path(Z['source']).read_bytes());R=T['m'];L=R-275;keys=[c['mode'] for c in Z['factor_subspace_bounds']]+[Z['fixed_axis']];A=[T[k] for k in keys];dims=[len(v[0]) for v in A];start=time.monotonic()
 H=Z['factor_subspace_bounds'];assert any(all(r['basis'] is not None for r in C['slots']) for C in H), 'need one-sided coverage for projection argument';BB=[basis_int(A[q][275:]) for q in range(3)];K=[]
 for B in BB:
    J={}
    for r in B:
       b=bits(r)
       for i,v in J.items():
          if b>>i&1:b^=v
       assert b;J[(b&-b).bit_length()-1]=b
    K.append(list(J));
 Q=[[[int(w) for w in v] for v in A[q][275:]] for q in range(3)];C0=[]
 for q in range(2):C0.append([basis_int(r['basis']) if r['basis'] is not None else BB[q] for r in H[q]['slots']])
 # Coordinates 1..n are dyad coefficients; coordinate zero is the constant right-hand term.
 rankeq={};increasing=[];cols=[];n=0
 for r in range(L):
    F=[bits(Q[k][r]) for k in range(3)];S=[]
    for u,b in enumerate(C0[0][r]):
       for v,c in enumerate(C0[1][r]):
          n+=1;S.append(n);cols.append([r+275,u,v]);a0=bits(b);b0=bits(c);need=1<<n
          for i,j,k in product((x for x in inds(a0) if x in K[0]),(x for x in inds(b0) if x in K[1]),(x for x in inds(F[2]) if x in K[2])):
             rankeq[i,j,k]=rankeq.get((i,j,k),0)^need
    for u,v,w in product(*[[x for x in inds(F[k]) if x in K[k]] for k in range(3)]):rankeq[u,v,w]=rankeq.get((u,v,w),0)^1
    increasing.append(S)
 B={}
 for row in rankeq.values():
    y=row
    while y>>1:
       l=y&~1;j=(l&-l).bit_length()-1
       if j not in B:B[j]=y;break
       y^=B[j]
    else:assert y==0
 F=sorted(set(range(1,n+1))-B.keys());X={j:1<<(i+1) for i,j in enumerate(F)};X[0]=1
 for k,e in sorted(B.items(),reverse=True):
    z=0
    for r in inds(e^(1<<k)):z^=X[r]
    X[k]=z
 # Explicit substitution check for every compact target coefficient.
 for row in rankeq.values():
    z=0
    for j in inds(row):z^=X[j]
    assert z==0
 print(dict(axis=keys[2],compact_dims=list(map(len,K)),n=n,rank=len(B),free=len(F),equations=len(rankeq),unique_expr=len(set(X.values())),elapsed=time.monotonic()-start),flush=True)
 with a.out.open('x') as q:json.dump(dict(source=Z['source'],tomography=str(a.tomo),fixed_axis=keys[2],variable_axes=keys[:2],ambient_bases=C0,modal_pivot_coordinates=K,dyad_atoms=cols,linear_dyad_variables=n,rank=len(B),fiber_dimension=len(F),compact_tensor_equations=len(rankeq),constraints_free=list(map(int,F)),affine_expr_by_slot=[[hex(X[r]) for r in S] for S in increasing],scope='Lossless linear part of the F2 relaxation for all exact fixed-factor ternary decompositions attached to this tomography. Dyad coordinates are affine functions of the free bits. All slot rank-one conditions are still needed.'),q,separators=(',',':'));q.write('\n')
if __name__=='__main__':main()
