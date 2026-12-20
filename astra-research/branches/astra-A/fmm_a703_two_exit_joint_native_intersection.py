"""Use actual, not projected-only, subspace overlap for the final independent two-exit pairs."""
import json,itertools
X=json.load(open('FMM-A701-two-independent-exit-retractions.json'))
F=json.load(open('FMM-A702-two-independent-residuals.json'))
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
def bits(x):return sum(1<<j for j in x)
def bas(V):
 B={}
 for v in V:
  while v:
   i=v.bit_length()-1
   if i not in B:B[i]=v;break
   v^=B[i]
 return list(B.values())
def rank(V):return len(bas(V))
def raw(h,axes):
 U,V=[O['uvw'[i]]for i in axes]
 C=[0]*len(U[0]);R=[0]*len(V[0])
 for i in h:
  u=bits(j for j,x in enumerate(U[i])if x%2);v=bits(j for j,x in enumerate(V[i])if x%2)
  for j,x in enumerate(U[i]):
   if x%2:C[j]^=v
  for j,y in enumerate(V[i]):
   if y%2:R[j]^=u
 return [bas(R),bas(C)]
out=[]
for case in F:
 B=case['block'];a=case['axis'];V=next(Q for Q in X if [Q['block'],Q['axis']]==[B,a])['nontrivial']
 for C in case['open_pairs']:
  S=[V[i]for i in C['ids']];A=[raw(Z['support'],[j for j in range(3)if j!=a])for Z in S]
  J=[]
  for k in range(2):
   joint=rank(A[0][k]+A[1][k]);projected=rank(S[0]['ambient'][k]+S[1]['ambient'][k]);delta=joint-projected
   J.append(dict(axis=k,combined_raw=joint,combined_exterior=projected,native_intersection=delta))
  good=[]
  for k in range(2):
   if len(S[0]['ambient'][k])==S[0]['r'] and J[k]['native_intersection']<=2 and S[0]['d'][1-k]!=S[1]['d'][1-k]:good.append(k)
   if len(S[1]['ambient'][k])==S[1]['r'] and J[k]['native_intersection']<=2 and S[0]['d'][1-k]!=S[1]['d'][1-k]:good.append(k+2)
  print(B,a,C['ids'],J,'closed',bool(good),flush=True)
  out.append(dict(block=B,axis=a,ids=C['ids'],stats=J,closed=bool(good)))
with open('FMM-A703-two-exit-joint-native-intersection.json','x')as f:json.dump(out,f,indent=2);f.write('\n')
