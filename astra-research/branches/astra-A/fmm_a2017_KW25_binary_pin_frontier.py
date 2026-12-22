"""Exact physical binary reduction: all pair supports and pinned charts."""
from collections import Counter
import itertools as it,json
from pathlib import Path
from fmm_a1823_affine_near_block_koszul_robustness import decode
from fmm_a1776_external_anchor_stopping_sets import frame

def enc(f):
 assert all(z.denominator==1 for w in f for z in w.values())
 return [sum((int(z)%2)<<k for k,z in w.items())for w in f]

def basis(V):
 D={}
 for v in V:
  while v:
   p=v.bit_length()-1
   if p not in D:D[p]=v;break
   v^=D[p]
 return sorted(D.items(),reverse=True)

def rem(v,D):
 for p,w in D:
  if v>>p&1:v^=w
 return v

def pin(A):
 rest=list(range(len(A)));walk=[]
 while True:
  found=False
  for i in rest:
   hh=[h for h in range(3)if rem(A[i][h],basis(A[j][h]for j in rest if i!=j))]
   if len(hh)>=2:
    rest.remove(i);walk.append([i,hh[:2]]);found=True;break
  if not found:break
 return walk,rest

def main():
 S,*_=frame();S=list(map(enc,S))
 Z=json.load(open('FMM-A2000-KW-A1538-aligned-localized-core-result.json'));K=[[enc([decode(w)for w in f])for f in Z[k]]for k in('core_original','core_new')]
 D=[[basis(t[h]for t in V)for h in range(3)]for V in K]
 O=[i for i in range(len(S))if i not in set(Z['moved_old'])]
 res=[{i:[rem(S[i][h],B[h])for h in range(3)]for i in O}for B in D]
 c=json.load(open('FMM-A2016-KW25-binary-wide-collisions-result.json'))
 a=json.load(open('FMM-A2004-aligned-23-pair-neighbor-frontier-result.json'))
 PP={tuple(z['extra']):z['actual']for z in a['cases']}
 C={}
 for row in c:
  if not row['profile']['complete']:continue
  C.setdefault(tuple(row['I']),[]).append((row['chart'],row['mode']))
 J=[];tally=Counter()
 for i,j in it.combinations(O,2):
  if any(sum(bool(x and x!=y)for x,y in zip(Q[i],Q[j]))>=2 or sum(bool(y and x!=y)for x,y in zip(Q[i],Q[j]))>=2 for Q in res):
   tally['immediate binary pin']+=1;continue
  for u,h in C.get((i,j),[]):
   F=K[u]+[S[i],S[j]];rest=list(range(25));ok=True;V=PP[(i,j)][u]
   for k,(g,h)in V['walk']:
    if k not in rest or not all(rem(F[k][ax],basis(F[l][ax]for l in rest if l!=k))for ax in (g,h)):
     ok=False;break
    rest.remove(k)
   if ok:
    assert sorted(V['groups'][0])==sorted(rest)
    tally['validated A2016 binary pin and residual']+=1;break
  else:
   v=[]
   for u in range(2):
    F=K[u]+[S[i],S[j]];p,r=pin(F)
    d=[len(basis(F[k][h]for k in r))for h in range(3)]
    v.append(dict(pins=p,rest=r,marginals=d))
   tally['needs further binary core proof']+=1;J.append(dict(I=[i,j],charts=v))
 assert sum(tally.values())==8385
 print(tally,flush=True)
 with Path('FMM-A2017-KW25-binary-pin-frontier-result.json').open('x')as file:json.dump(dict(tally=tally,unclosed=J),file,indent=2)
if __name__=='__main__':main()
