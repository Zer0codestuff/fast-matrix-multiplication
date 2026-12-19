"""Cross different six-product types in one common actual output subspace, without relabeling them independently."""
from pathlib import Path
from itertools import product,combinations,combinations_with_replacement
from fractions import Fraction
from math import comb
from collections import Counter
import argparse,json,random
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import rank,ix,xor,koszul,mul
from fmm_a495_native_escape_depth_two_three_independent import eliminate
from fmm_a500_exact_macro_grade_dictionary_cover import bx,coordinates
from fmm_a478_coupled_macro_substitution_closure import compact
from fmm_a545_exceptional_quotient_capacity_lower_bounds import flag
from fmm_a492_verified_mixed_bridge_seed_generator import coeff,V

def profile(T,D):
 U,V0,W=list(zip(*T));u,v,w=D;R={}
 if u==w:
  M=[tuple(xor(W0 for U0,V1,W0 in T if U0>>j&1 and ((V1&t).bit_count()%2))for j in range(u))for t in range(1,1<<v)];cm=-1
  for B in [z for z in M if rank(z)==u][:4]:
   O={xor(B[j]for j in ix(a)):a for a in range(1<<u)};I=[O[1<<p]for p in range(u)];L=[mul(I,m)for m in M];
   cm=max(cm,max(rank([a^b for a,b in zip(mul(C,E),mul(E,C))])for C,E in combinations(L,2)))
   if u+Fraction(cm,2)>=6:break
  if cm>=0:R['comm']=u+Fraction(cm,2)
 for c,p in [(3,1),(4,1),(4,2),(5,2),(6,2),(6,3)]:
  if c>v:continue
  best=0;z=comb(c-1,p)
  for H in flag(v,c):
   B0=[sum(((x&t).bit_count()%2)<<j for j,t in enumerate(H))for x in V0]
   best=max(best,koszul(U,B0,W,u,c,w,p))
   if best==6*z:break
  R[f'w{c}p{p}']=Fraction(best,z)
 return R
def main():
 P=argparse.ArgumentParser();P.add_argument('table',type=Path);P.add_argument('seeds',type=Path);P.add_argument('out',type=Path);P.add_argument('--cap',type=int,default=80);a=P.parse_args()
 L=a.seeds.read_text().splitlines();S=[[tuple(map(int,t.split()))for t in L[1+15*j:1+15*(j+1)]]for j in range(int(L[0]))]
 H=[];G=None
 for l in a.table.read_text().splitlines():
  if l.startswith('GROUP '):
   g,n=map(int,l.split()[1:]);G=[g,n,[]];H.append(G)
  if l.startswith('FLAG '):
   s,m,v,u,w=map(int,l.split()[1:])
   if int(u).bit_count()==4 and int(w).bit_count()==4:G[2].append((s,m,v,u,w))
 R=[];Q=[];cache={};rr=random.Random(608);seen=set()
 for g,n,L in H:
  if len(L)<2:continue
  forms=sorted(eliminate((g>>(9*j))&511 for j in []) if False else [((g>>(9*j))&511)for j in range(6)if(g>>(9*j))&511]);B,K=bx(forms);assert len(B)==len(forms)and not K;e=len(forms)
  A=[]
  for s,m,v,ku,kw in L:
   old=sorted([S[s][i]for i in ix(m)],key=lambda z:z[1]);U=[x[0]for x in old];W=[x[2]for x in old];du,U=compact(U);dw,W=compact(W);V0=[coordinates(z[1],B)for z in old];assert du==dw==4 and all(V0)
   T=list(zip(U,V0,W));kv=sum(1<<u for u in range(64)if not xor(V0[j]for j in ix(u)));key=(ku,kv,kw)
   if key not in cache:cache[key]=profile(T,[du,e,dw])
   A.append(dict(seed=s,mask=m,factors=T,profile=cache[key],key=key))
  counted=Counter()
  recipes=list(combinations_with_replacement(range(len(A)),4));rr.shuffle(recipes)
  for J in recipes[:10000]:
   if len(set(J))<2:continue
   B1=[A[j]for j in J];P0=[d['profile']for d in B1];K=set.intersection(*(set(h)for h in P0));best=max((sum(h[k]for h in P0)for k in K),default=Fraction(16))
   if best>23:counted['certified']+=1;continue
   counted['open']+=1
   T=[(u<<(6*p),V(p,v),w<<(6*p))for p,z in enumerate(B1)for u,v,w in z['factors']]
   assert coeff(T,24,27,24)
   mode=tuple(J);R.append(dict(group=g,dim=e,indices=mode,score=str(best),flags=[dict(s=z['seed'],m=z['mask'],factors=z['factors'],profile={k:str(v)for k,v in z['profile'].items()})for z in B1],terms=T))
  Q.append(dict(g=g,dim=e,available=len(A),counts=counted));print(g,e,len(A),dict(counted),flush=True)
 R.sort(key=lambda t:(Fraction(t['score']),-len(set(t['indices'])),t['group']));R=R[:a.cap]
 with a.out.open('x')as fp:json.dump(dict(source=str(a.table),groups=Q,profile_cache=len(cache),seeds=R,scope='Four production flags using the same actual output subspace: no independent output relabeling. A common generic projection can realize each local open-condition exterior or square-output commutator witness simultaneously over algebraic closure, since projection to each local block is surjective, so add the fractional rank-contributions before rounding. Candidates not closed need further actual global checks.'),fp,indent=2);fp.write('\n')
 print('done',len(Q),len(cache),'open',len(R),Counter(r['score']for r in R),flush=True)
if __name__=='__main__':main()
