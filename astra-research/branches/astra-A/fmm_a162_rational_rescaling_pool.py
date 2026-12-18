"""Exact quotient dimensions for arbitrary coefficient rescaling of native and D13 product directions."""
from fmm_a153_exact_term_pool import *
from fmm_a26_integral_smith_basis import primitive
from flint import fmpz_mat
def primitive_triple(t):
    M=list(map(primitive,t));q=M[0][1]*M[1][1]*M[2][1]
    return tuple(tuple(map(int,x[0])) for x in M),q
def coefficient_rows(P,sh):
    W=defaultdict(list)
    for h,t in enumerate(P):
       for j,s in sp((t,1),sh):W[j].append((h,s))
    H=set()
    for B in W.values():
       if B[0][1]<0:B=[(i,-x) for i,x in B]
       H.add(tuple(B))
    return H
def rank(P,sh):
    W=coefficient_rows(P,sh);n=len(P)
    def row(v):
       w=[0]*n
       for j,k in v:w[j]=k
       return w
    M=fmpz_mat([row(v) for v in W]);return int(M.rank()),len(W)
def main():
  import argparse
  p=argparse.ArgumentParser()
  p.add_argument('d13',type=Path);p.add_argument('output',type=Path);p.add_argument('native',nargs='+',type=Path)
  a=p.parse_args()
  sh,T=data(a.d13);U=[primitive_triple(z) for z in T];L=list(z[0] for z in U)
  assert len(set(L))==len(L)
  R=[];E=set()
  for f in a.native:
     s,V=srcdata(f);assert s==sh
     E.update(primitive_triple(z)[0] for z in V)
  for size in (1,len(a.native)) if len(a.native)>1 else (1,):
     if size==1:
        s,V=srcdata(a.native[0]);Q=sorted(set(primitive_triple(z)[0] for z in V))
     else:Q=sorted(E)
     P=sorted(set(Q)|set(L));r,e1=rank(Q,sh);s,e2=rank(P,sh)
     null=len(L)-(s-r);overlap=len(set(Q)&set(L))
     O=dict(native_sources=size,native_primitive_directions=len(Q),d13_primitive_directions=len(L),
      exact_shared_primitive_directions=overlap,native_rational_rank=r,combined_rational_rank=s,
      native_distinct_coordinate_rows=e1,combined_distinct_coordinate_rows=e2,d13_quotient_nullity=null,
      only_residual_relation_is_full_d13=(null==1),nonintegral_d13_weights=sum(u.denominator!=1 for v,u in U))
     R.append(O);print(O,flush=True)
  with a.output.open('x') as q:json.dump(dict(format=sh,input_candidates=[str(x) for x in a.native],results=R,
       scope='Exact rational column ranks of primitive rank-one product tensors. Any single quotient kernel line is the known full D13 coefficient vector; arbitrary integer rescaling of its supports cannot partially blend them.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
