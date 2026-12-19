"""Compute exact overlap-intersection algebra for 14 retained native cores after one output is removed."""
from pathlib import Path
from itertools import product
import argparse,json,collections
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import rank,ix

def mulcols(A,x):return sum(((A[i]&x).bit_count()%2)<<i for i in range(len(A)))
def inner(x,m):return sum(mulcols((m&3,m>>2),x>>(2*j)&3)<<(2*j)for j in range(3))
def transpose(m):return (m&9)|((m>>1)&2)|((m<<1)&4)
def dy(a,b,n):return sum(1<<(n*i+j)for i,j in product(ix(a),ix(b)))
def triple(a,b,c):return sum(1<<(48*i+6*j+k)for i,j,k in product(ix(a),ix(b),ix(c)))
def xr(X):
 r=0
 for x in X:r^=x
 return r

def quotient(v,x):
 r=x.bit_length()-1
 if v>>r&1:v^=x
 return ((v>>(r+1))<<r)|(v&((1<<r)-1))
def posvec(T):return [tuple(t)for t in T]
def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args();d=json.loads(a.source.read_bytes());T=posvec(d['cores'][3]['canonical_slots']);orig={dy(u,w,6)for u,v,w in T};F={}
 def add(x):
  while x:
   i=x.bit_length()-1
   if i not in F:F[i]=x;return 0
   x^=F[i]
  return x
 for z in orig:add(z)
 def inspan(x):
  while x and x.bit_length()-1 in F:x^=F[x.bit_length()-1]
  return x==0
 dyads=[(u,w)for u in range(1,64)for w in range(1,64)if inspan(dy(u,w,6))];R=[];assert len(F)==15
 for j,(u0,x,w0) in enumerate(T):
  Z=[(u,quotient(v,x),w)for k,(u,v,w) in enumerate(T)if k!=j];L=[triple(u,v,1<<p)for u,v,w in Z for p in range(6)];M=[triple(1<<p,v,w)for u,v,w in Z for p in range(6)];dims=[rank(P)for P in [L,M,L+M]];P=[xr(triple(inner(u,1<<p),v,w)for u,v,w in Z)for p in range(4)];Q=[xr(triple(u,v,inner(w,transpose(1<<p)))for u,v,w in Z)for p in range(4)];assert P==Q
  dim=dims[0]+dims[1]-dims[2];
  F0=[(a,b)for a in range(1,16)for b in range(1,16)if not any(inner(u,a) and inner(w,b)for u,v,w in Z)];R.append(dict(slot=j,output=x,output_rank=rank([(x>>(3*p))&7 for p in range(3)]),pair_ranks=[dims[0]//6,dims[1]//6],overlap_dimension=dim,inner_algebra_rank=rank(P),zero_joint_pairs=F0));
 print('dyads',len(dyads),'profiles',collections.Counter((tuple(x['pair_ranks']),x['overlap_dimension'],x['inner_algebra_rank'],len(x['zero_joint_pairs']))for x in R),flush=True)
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),native_rankone_dyads=dyads,records=R,scope='Fully tests all 63×63 nonzero WU dyads in 15-dimensional canonical span and all 15 choices of erased V direction occurring in native recipe. Overlap is actual 288-dimensional tensor intersection (UV span tensor W) ∩ (U tensor VW span). The standard inner 2×2 action appears from both sides exactly; the census tests whether it exhausts the intersection and whether two nonzero tail transforms could avoid simultaneous activation in original terms.'),f,indent=2);f.write('\n')
if __name__=='__main__':main()
