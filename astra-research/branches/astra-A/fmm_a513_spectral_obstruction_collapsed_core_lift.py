"""Full rational-frame obstruction via saturated color subspace and binary spectral multiplicities."""
from pathlib import Path
from itertools import product,combinations
from functools import lru_cache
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
  for k in sorted(B):
   if x>>k&1:
    y,u=B[k];x^=y;c^=u
  if x:B[(x&-x).bit_length()-1]=(x,c)
  else:L.append(c)
 return L

def mul(A,B):return tuple(xor(A[i]for i in ix(x))for x in B)
def cols(x):return tuple(x>>(8*j)&255 for j in range(8))
def sumat(A,B):return tuple(x^y for x,y in zip(A,B))
I=tuple(1<<j for j in range(8));Iw=matid(255)

@lru_cache(None)
def idempotent_part(x):
 P=cols(x);N=mul(P,P);N=mul(N,N);N=mul(N,N);# 8th power kills every generalized 0 eigenspace and takes 1+nilpotent to identity.
 if mul(N,N)!=N:return None
 r=rank(N)
 if r not in (0,4,8):return None
 return N

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--alt',type=Path,action='append',default=[]);a=p.parse_args();R=[]
 for f in [a.source]+a.alt:
  T=read_mpl(f)if f.suffix=='.mpl'else read_json(f);D,steps,m=sat2(T);S=eliminate(D);r0=len(S);H=[[normal(1<<((8*j+t)*24+(8*i+s)),S)for i,j in product(range(3),repeat=2)]for t,s in product(range(8),repeat=2)];
  @lru_cache(None)
  def F(p):return [xor(H[i][j]for i in ix(p))for j in range(9)]
  cnt=collections.Counter();mass=0
  for B in range(1,512):
   K=ker([xor(h[j]for j in ix(B))for h in H]);mass+=1<<len(K);assert mass<20000000
   for p0 in span(K):cnt[p0]+=1
  assert all(t&(t+1)==0 for t in cnt.values());spec={p0 for p0 in cnt if idempotent_part(p0)is not None};
  stats=collections.Counter();best=None;bv=[];seen=set()
  for p0,q in combinations(sorted(spec-{0,Iw}),2):
   C=frozenset(span([Iw,p0,q]));
   if len(C)!=8 or C in seen:continue
   seen.add(C)
   A,B=cols(p0),cols(q)
   if mul(A,B)!=mul(B,A):stats['noncommuting']+=1;continue
   if not C<=spec:stats['color_outside_rk8_or_spectrum']+=1;continue
   P,Q=idempotent_part(p0),idempotent_part(q);J=[rank(mul(x,y))for x,y in product([P,sumat(I,P)],[Q,sumat(I,Q)])];
   nonzero=[x for x in J if x]
   if len(nonzero) not in (1,2,4)or any(x!=8//len(nonzero)for x in nonzero):stats['wrong_joint_mult']+=1;continue
   r=rank(F(p0)+F(q));stats['passed_necessary']+=1
   if best is None or r<best:best=r;bv=[]
   if r==best and len(bv)<10:bv.append(dict(P=hex(p0),Q=hex(q),joint=J))
  cut_lb=9 if best is None else min(9,best)
  byrank=collections.Counter(rank(F(p0))for p0 in spec);
  rr=dict(source=str(f),pair_rank=r0,colors_with_some_outer_fiber=len(cnt),spectral_colors=len(spec),spectral_color_rank_hist=sorted(byrank.items()),censused_rank_le8_colors_color_subspaces_min_residue=best,certified_q_residue_lower_bound=cut_lb,mandatory_extra_for_this_full_original_dyad_span=cut_lb,scope_rank_lower_if_keep_full_span=r0+cut_lb,graded_checks=stats,best_necessaries=bv)
  R.append(rr);print({k:v for k,v in rr.items()if k!='best_necessaries'},flush=True)
 with a.out.open('x')as f:json.dump(dict(schemes=R,scope='For any rational three-dimensional color span conjugate to the D4 macro color span, saturate its integer basis at 2; integral colors have rational 2-integral eigenvalues by monicity, evaluating affine functions on the four joint sites. Binary reduction is commuting and has only 0/1 generalized eigenvalues with joint multiplicities 8, 4+4, or 2+2+2+2. Any proposed small quotient rank ≤8 puts each residue color in the exhaustive outer-fiber census. Enumerating all reduced planes through identity obeying these necessary spectral tests gives a rigorous residual rank lower bound for all rational inner frames with the full referenced collapsed dyad span kept. Does not limit algorithms dropping/altering that span or unrelated algorithms.'),f,indent=2);f.write('\n')
if __name__=='__main__':main()
