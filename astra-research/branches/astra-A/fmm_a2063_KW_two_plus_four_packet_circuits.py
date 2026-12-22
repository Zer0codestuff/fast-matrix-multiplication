"""A2063: four-packet marginal contact circuits via exact finite
pair-span collision hashing; localize genuinely new two-plus fusions."""
from pathlib import Path
from itertools import combinations
from collections import Counter,defaultdict
import argparse,json
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2017_KW25_binary_pin_frontier import enc,basis
from fmm_a1992_KW_rank153_F2_mod4_audit import inds

def span(V):
 S=[0]
 for v in V:S +=[x^v for x in S]
 return S[1:]
def main():
 P=argparse.ArgumentParser()
 P.add_argument('--output',default='FMM-A2063-KW-two-plus-four-packet-contact-result.json')
 Q=P.parse_args()
 p,F=next(load());F=list(map(enc,F))
 Z=json.load(open('FMM-A2052-KW-nonuniform-all-field-flip-certificate-result.json'));assert p==Z['source']
 S=json.load(open('FMM-A2061-KW-full-binary-native-one-plus-shell-result.json'));P=Z['packets'];M=len(P)
 C={tuple(J):frozenset(K)for J,K in S['all_pairs']}
 E=[[[F[g[i]][h]for i in Z['bases'][j][h][0]]for h in range(3)]for j,g in enumerate(P)]
 B=[[span(g[h])for h in range(3)]for g in E]
 R={};T=Counter()
 for h in range(3):
  H=defaultdict(list)
  for i,j in combinations(range(M),2):
   for x in B[i][h]:
    for y in B[j][h]:
     z=x^y
     assert z
     H[z].append((i,j,x,y))
  T['root axis paired sums']+=sum(map(len,H.values()));T['distinct values']+=len(H)
  for z,L in H.items():
   for (i,j,x,y),(k,l,u,v)in combinations(L,2):
    if len({i,j,k,l})!=4:continue
    V=tuple(sorted((i,j,k,l)))
    q=R.setdefault(V,{})
    q.setdefault(((i,j),(k,l)),[h,z,[x,y,u,v]])
 def closure(I):
  J0=set(I)
  while True:
   B0=[basis(v for i in J0 for v in E[i][h])for h in range(3)]
   V=set()
   for k in range(M):
    if k in J0:continue
    for h in range(3):
     if len(basis([v for p,v in B0[h]]+E[k][h]))<len(B0[h])+len(E[k][h]):
      V.add(k);break
   if not V:return tuple(sorted(J0))
   J0.update(V)
 O=[];Cl={}
 for K,z in sorted(R.items()):
  # Only keep fusions no single previous closure contains, and where at
  # least one witness splits into two disjoint previous closures.
  if any(set(K)<=C[i,j]for i,j in combinations(K,2)):continue
  L=[(J,Q)for J,Q in z.items()if not (C[J[0]]&C[J[1]])]
  if not L:continue
  V=closure(K)
  if V not in Cl:Cl[V]=dict(groups=V,products=sorted(x for i in V for x in P[i]),contacts=[])
  [[i,j],[k,l]],w=L[0]
  Cl[V]['contacts'].append(dict(root=K,axis=w[0],intersection=w[1],vectors=w[2],pairing=[[i,j],[k,l]]))
  if len(Cl[V]['contacts'])<=3:
   O.append(dict(root=K,pair2=[i,j,k,l],union=V,axis=w[0],w=w[1]))
 T['quadruples with paired contact']=len(R)
 T['distinct new closure supports']=len(Cl)
 T['all qualifying root choices']=sum(len(x['contacts'])for x in Cl.values())
 print('counts',T,'local_widths',Counter(len(x['products'])for x in Cl.values()),flush=True)
 with Path(Q.output).open('x')as file:json.dump(dict(source=p,counts=T,supports=list(Cl.values())),file,indent=2)
if __name__=='__main__':main()
