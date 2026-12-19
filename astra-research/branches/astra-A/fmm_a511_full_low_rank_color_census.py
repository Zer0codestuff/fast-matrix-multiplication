"""Complete finite color-rank census: dualize onto 511 outer contractions, not 2^64 colors."""
from pathlib import Path
from itertools import product,combinations
import argparse,json,collections
from fmm_a510_collapsed_rank55_macro_lifting_gap import sat2,read_mpl,read_json,matid
from fmm_a495_native_escape_depth_two_three_independent import eliminate,normal,rank,span
from fmm_a498_exact_offdiagonal_grade_lifts import ix

def xor(xs):
 c=0
 for x in xs:c^=x
 return c

def ker(A):
 B={};L=[]
 for i,x in enumerate(A):
  c=1<<i
  while x:
   m=x.bit_length()-1
   if m not in B:B[m]=(x,c);break
   y,v=B[m];x^=y;c^=v
  if not x:L.append(c)
 return L

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--alt',type=Path,action='append',default=[]);p.add_argument('--cap',type=int,default=20000000);a=p.parse_args();R=[]
 for f in [a.source]+a.alt:
  T=read_mpl(f)if f.suffix=='.mpl'else read_json(f);D,steps,m=sat2(T);S=eliminate(D);r0=len(S);H=[[normal(1<<((8*j+t)*24+(8*i+s)),S)for i,j in product(range(3),repeat=2)]for t,s in product(range(8),repeat=2)];Qrank=59-r0;need=9-Qrank;assert 1<=need<=9
  P={};c=collections.Counter();mass=0
  for B in range(1,512):
   K=ker([xor(h[j]for j in ix(B))for h in H]);c[len(K)]+=1;mass+=1<<len(K)
   if mass>a.cap:raise ValueError(('resource bound',f,mass,B,c))
   for p0 in span(K):P[p0]=P.get(p0,0)+1
  assert all(t&(t+1)==0 for t in P.values());E={p0 for p0,n in P.items()if n>=(1<<need)-1};
  def F(p0):return [xor(H[i][j]for i in ix(p0))for j in range(9)]
  assert all(rank(F(x))==9-(P[x]+1).bit_length()+1 for x in E)
  assert matid(255)in E;E1=E-{0,matid(255)};W=[];L=0;minrank=None;
  for x,y in combinations(sorted(E1),2):
   C=span([matid(255),x,y]);
   if len(C)!=8 or not C<=E:continue
   L+=1;r=rank(F(x)+F(y));minrank=r if minrank is None else min(minrank,r)
   if r<=Qrank:W.append((x,y,r));
  r=dict(source=str(f),rank_basis=r0,required_low_rank_cut=Qrank,outer_kernel_size_hist=sorted(c.items()),enumerated=sum(P.values()),unique_colors=len(P),low_rank_colors=len(E),low_rank_color_span=rank(E),low_rank_color_family=[hex(x)for x in sorted(E)],qualifying_color_plane_count=L,minimum_joint_residue_if_plane=minrank,positive_plane=W[:10]);R.append(r);print({k:v for k,v in r.items()if k not in ('low_rank_color_family','positive_plane')},flush=True)
 with a.out.open('x')as f:json.dump(dict(schemes=R,scope='For every nonzero B in binary M3, exactly enumerate the kernel {P:B⊗P∈S}. Aggregate fiber dimensions from Boolean counts and exhaust all three-dimensional color spans with identity and required small combined quotient residue. Dichotomy applies to all Q color frames by reducing the saturated integer basis of their color subspace and the separately saturated native dyad span; no good-reduction assumption on individual projectors.'),f,indent=2);f.write('\n')
if __name__=='__main__':main()
