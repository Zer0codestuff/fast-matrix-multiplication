"""Combine distinct exact mixed pair spaces without changing the target coefficients."""
from pathlib import Path
from itertools import combinations
import argparse,collections,random,json
from fmm_a495_native_escape_depth_two_three_independent import eliminate
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import rank,ix
from fmm_a492_verified_mixed_bridge_seed_generator import coeff

def word(u,w):return sum(u<<(16*j)for j in ix(w))
def strip(x,d,p,n):return sum(((x>>(d*k))&((1<<p)-1))<<(k*p)for k in range(n))
def compact(z):return tuple(strip(x,d,p,n)for x,d,p,n in zip(z,[6,9,6],[4,6,4],[4,3,4]))
def canon(S):
 B=eliminate(S);return tuple((B[p]^__import__('functools').reduce(int.__xor__,[],0))for p in []) if False else tuple(__import__('fmm_a495_native_escape_depth_two_three_independent').normal(B[p],{q:x for q,x in B.items()if q!=p})for p in sorted(B))
def main():
 P=argparse.ArgumentParser();P.add_argument('source',type=Path);P.add_argument('log',type=Path);P.add_argument('out',type=Path);P.add_argument('--cap',type=int,default=128);a=P.parse_args();d=json.loads(a.source.read_text());T=d['packet']['factors'];M=[(u<<(4*k),(1<<i)<<(6*k)if k<3 else (1<<i)|(1<<(i+6))|(1<<(i+12)),w<<(4*k))for k in range(4)for i,(u,v,w)in enumerate(T)];E=coeff(M,16,18,16)
 S=[M];D={canon([word(u,w)for u,v,w in M])};L=a.log.read_text().splitlines();rr=random.Random(594);I=[]
 for i,s in enumerate(L):
  if s.startswith(('POOL ','RANK_MAX_MIXED ','NEW_MIXED ')):
   n=int(s.split()[1]);
   if n<=27:I.append((n,i))
 rr.shuffle(I)
 for n,i in I:
  X=[compact(tuple(map(int,t.split())))for t in L[i+1:i+1+n]]
  assert coeff(X,16,18,16)==E
  q=canon([word(u,w)for u,v,w in X])
  if q not in D:D.add(q);S.append(X)
  if len(S)>=240:break
 N={};i0=0
 for i,j in combinations(range(len(S)),2):
  X,Y=S[i],S[j];K=[word(u,w)for u,v,w in X+Y];r=rank(K)
  if r>29 or r<26:continue
  t=canon(K)
  if t not in N:N[t]=(i,j)
 R=[]
 for r0 in range(26,30):
  H=[(K,v)for K,v in N.items()if len(K)==r0];rr.shuffle(H)
  for K,(i,j) in H[:a.cap//4]:
   A=S[i]+[(u,0,w)for u,v,w in S[j]];assert coeff(A,16,18,16)==E
   R.append(dict(dim=r0,bases=[i,j],terms=A))
 f=a.out.with_suffix('.txt')
 with f.open('x')as fp:
  print(len(R),file=fp)
  for q in R:
   print(len(q['terms']),file=fp)
   for t in q['terms']:print(*t,file=fp)
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),independent_pair_spaces=len(S),candidate_counts=collections.Counter(map(len,N)),sample=[{k:v for k,v in q.items()if k!='terms'}for q in R],scope='Union of pairs of genuinely different mixed and pure rank25–27 seed pair spaces, exact fixed target coefficient replay. Added columns carry zero output coefficients.'),fp,indent=2);fp.write('\n')
 print(len(S),collections.Counter(map(len,N)),len(R),flush=True)
if __name__=='__main__':main()
