"""Rational mixed-axis contact directed search on new strict-153 sign classes.
Remains exact, bounded. Directed diversification uses actual finite contact roots,
then universal paired-bank rebase pressure rather than unstructured flip counts."""
from pathlib import Path
import collections as co,itertools as it,random,json,time
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import contact_parameters
from fmm_a1371_realize_connected_contact_cascade import flip
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer
from fmm_a1245_portal_jet_rank_cleanup import pairtrim,canon,tensor
from fmm_a1988_KauersWood_seed_simultaneous_spectral_deflation import read,loadK,mtx,sample,rebase
from fmm_a270_same_factor_simultaneous_semisimple import rank_lower_lemma

def modkit(S,h):
 G=co.defaultdict(list);a,b=(h+1)%3,(h+2)%3
 for i,t in enumerate(S):G[m.ray(t[h])].append(i)
 C=[];E=[]
 for key,I in G.items():
  for i,j in it.product(I,repeat=2):
   if i==j:E.append(len(C))
   C.append(outer(S[i][a],S[j][b]))
 # m.pm only uses its documented fixed p.
 _,K=dependencies(C,m.P);_,L=dependencies([C[i]for i in E],m.P)
 return len(K),len(L),[len(I)for I in G.values()]
def score(S):
 G=[modkit(S,h)for h in range(3)]
 return (sum(x[1]for x in G),sum(x[0]for x in G),
         sum(sum(n*(n-1)//2 for n in x[2])for x in G)),G
def raycan(S):
 return tuple(sorted((tuple(m.ray(w)for w in t),str(__import__('math').prod(w[min(w)]for w in t)))for t in S))
def rootpairs(S):
 for h in range(3):
  B=co.defaultdict(list)
  for i,t in enumerate(S):B[m.ray(t[h])].append(i)
  for I in B.values():
   for i,j in it.permutations(I,2):
    K=contact_parameters(S,h,i,j)
    for t,P in K.items():
     if not t:continue
     yield h,i,j,t,P

def main():
 P=[Path('FMM-A1994-KW-strict153-verified-seed.txt')]+[Path(f'FMM-A1996-KW-sign-gauge-153-{k}.txt')for k in (0,1,2,4,8,12)]
 R=[];seen=set();B=[(str(p),read(p))for p in P];best=None;now=time.monotonic();deadline=now+95
 prior=tuple(m.brent(S)for _,S in B);assert set(prior)=={46656}
 for depth in (0,1,2):
  C=[];stats=co.Counter()
  for name,S in B:
   if time.monotonic()>deadline or best:break
   for h,i,j,t,ports in rootpairs(S):
    if time.monotonic()>deadline or best:break
    A,V=flip(S[i],S[j],h,t)
    if not all(A)or not all(V):continue
    U=canon([A if k==i else V if k==j else f for k,f in enumerate(S)])
    key=raycan(U)
    if key in seen:continue
    seen.add(key);stats['states']+=1
    s,G=score(U);W=U
    if len(U)<153 or s[0]:
     W=pairtrim(U)
    if len(W)>=153 and s[1]:
     stats['modular_rebase_port']+=1
     for a,(r,_,_)in enumerate(G):
      if not r:continue
      M,C0,K0=loadK(U,a)
      for q in sample(K0):
       if time.monotonic()>deadline:break
       E=rank_lower_lemma(mtx(M,q))
       if E is None:continue
       T=pairtrim(rebase(U,M,a,E))
       if len(T)<len(W):W=T
       break
    if len(W)<153:
     assert m.brent(W)==46656 and tensor(W)==tensor(S)
     best=dict(rank=len(W),source=name,move=[h,i,j,str(t)],ports=sorted(ports))
     m.dump_tape(f'FMM-A1999-KW-genuine-reduction-r{len(W)}.json',W,best.copy())
     print('VERIFIED',best,flush=True)
     break
    C.append((s,len(ports),-abs(t.numerator)-t.denominator,name,[h,i,j,str(t)],U))
  R.append(dict(depth=depth,number_seeds=len(B),summary=stats,max_score=max([c[0]for c in C],default=None),elapsed=time.monotonic()-now))
  print(R[-1],flush=True)
  C.sort(key=lambda t:(t[0],t[1],t[2]),reverse=True)
  B=[(f'{name}:{tuple(x)}',U)for _,_,_,name,x,U in C[:24]]
  if not B or best or time.monotonic()>deadline:break
 with Path('FMM-A1999-KW-mixed-contact-search-result.json').open('x')as file:json.dump(dict(lanes=len(seen),statuses=R,verified=best),file,indent=2)
if __name__=='__main__':main()
