"""A2061: certify the full native one-plus fusion shell over F2."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import json
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2017_KW25_binary_pin_frontier import enc,basis,pin
from fmm_a2018_KW25_binary_full_shell import tensor,compact,check

def main():
 p,F=next(load());F=list(map(enc,F))
 Z=json.load(open('FMM-A2052-KW-nonuniform-all-field-flip-certificate-result.json'));assert p==Z['source']
 P=Z['packets'];M=len(P)
 E=[[[F[g[i]][h]for i in Z['bases'][j][h][0]]for h in range(3)]for j,g in enumerate(P)]
 Q=[json.load(open(x))for x in ('FMM-A2058-KW-excess-four-smallest-fusion-result.json','FMM-A2059-KW-excess-four-second-fusion-result.json','FMM-A2059-KW-excess-four-third-fusion-result.json')]
 assert all(x['profile'][0]==0 for x in Q)
 cert={tuple(x['products']):x['profile']for x in Q}
 En=json.load(open('FMM-A2055-KW-nonuniform-pair-fusion-rank-result.json'))['results']
 NN={tuple(x['packets']):x for x in En}
 def closure(I):
  J0=set(I)
  while True:
   B=[basis(v for i in J0 for v in E[i][h])for h in range(3)]
   V=set()
   for k in range(M):
    if k in J0:continue
    for h in range(3):
     if len(basis([v for p,v in B[h]]+E[k][h]))<len(B[h])+len(E[k][h]):
      V.add(k);break
   if not V:return tuple(sorted(J0))
   J0.update(V)
 def proof(J):
  if J in NN:
   x=NN[J];P0=x['proof']
   if P0:return [x['r'],x['local_r'],P0]
   I=tuple(x['products'][i]for i in x['rest']);q=cert.get(I)
   if q:return [x['r'],x['local_r'],['A2058/59',q]]
  H=sorted(k for j in J for k in P[j]);T=[F[x]for x in H];W,I0=pin(T)
  K=[T[j]for j in I0];V,d=compact(tensor(K));r=len(I0)
  t=check(V,d,r)if r else ['all pins']
  return [len(H),r,t]
 H=Counter();C={};bad=[];S=[]
 for J in combinations(range(M),2):
  K=closure(J)
  if K not in C:C[K]=proof(K)
  r,s,t=C[K];H[len(K),r,bool(t)]+=1
  if not t:bad.append([J,K,r,s])
  S.append([J,K])
 print('binary closures',len(S),'unique',len(C),'unclosed',len(bad),'dist',sorted(H.items()),flush=True)
 with Path('FMM-A2061-KW-full-binary-native-one-plus-shell-result.json').open('x')as file:json.dump(dict(source=p,counts=[[list(k),v]for k,v in sorted(H.items())],all_pairs=S,certificates=[[k,v]for k,v in C.items()],open=bad),file,indent=2)
if __name__=='__main__':main()
