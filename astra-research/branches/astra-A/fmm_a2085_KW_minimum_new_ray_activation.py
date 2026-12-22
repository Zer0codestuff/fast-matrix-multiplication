"""A2085: exact minimum new common ray overhead on four native groups,
using actual paired bank marginals rather than the larger packet envelope."""
from itertools import product
from pathlib import Path
from collections import Counter
import json
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2017_KW25_binary_pin_frontier import enc
from fmm_a2070_KW_two_relation_balanced_rank_sieve import grouped,mat_rank,factor
from fmm_a2027_KW_nonuniform_sections import dyad,tensor
from fmm_a1992_KW_rank153_F2_mod4_audit import rank

def pair_candidates(A,B):
 # If the total rank after adding Z to both banks equals the original sum,
 # its full row and col spaces lie within the respective summed marginals.
 a,b=factor(A),factor(B);K=a+b
 U=[x for x,y in K];V=[y for x,y in K]
 assert rank(U)==rank(V)==len(K)
 D=[dyad(x,y)for x in U for y in V]
 qq=[0]
 for x in D:qq += [x^u for u in qq]
 return [z for z in qq[1:]if mat_rank(A^z)+mat_rank(B^z)==len(K)]

def main():
 p,F=next(load());F=list(map(enc,F))
 E=json.load(open('FMM-A2052-KW-nonuniform-all-field-flip-certificate-result.json'));K=E['packets']
 X=json.load(open('FMM-A2063-KW-two-plus-four-packet-contact-result.json'))['supports']
 T=next(x for x in X if len(x['products'])==153)
 B=[{v:(m,I)for v,m,I in grouped(F,h)}for h in range(3)]
 P={};C=Counter();R=[]
 for o in T['contacts']:
  h=o['axis'];g=[q for D in o['pairing']for q in D];v=o['vectors'];C['abstract']+=1
  if not all(w in B[h]and any(i in K[q]for i in B[h][w][1])for q,w in zip(g,v)):continue
  C['literal native']+=1
  banks=[B[h][x][0]for x in v];I=[B[h][x][1]for x in v]
  assert all(all(i in K[q]for i in J)for q,J in zip(g,I))
  d=[]
  for j in (0,2):
   x=tuple(sorted((v[j],v[j+1])));key=h,x
   if key not in P:P[key]=pair_candidates(banks[j],banks[j+1])
   d.append(P[key])
  a,b=factor(banks[0])+factor(banks[1]),factor(banks[2])+factor(banks[3])
  k0=len(a)+len(b)
  x=k0-rank([u for u,v in a+b]);y=k0-rank([v for u,v in a+b])
  C[f'intersection {x},{y}']+=1
  # The mathematical two-axis gate requires both dimensions nonzero;
  # for small controls enumerate the actual sparse paired subproblem
  # regardless, checking that the gate does not miss any candidate.
  z0=o['intersection'];assert z0 not in B[h]
  found=0
  for u,w in product(*d):
   r=mat_rank(u^w)
   if r!=1:continue
   assert x and y;found+=1
   a,b=(h+1)%3,(h+2)%3
   G=[t for i,t in enumerate(F)if all(i not in J for J in I)]
   for f,m,t in zip(v+[z0],banks+[0],(u,u,w,w,u^w)):
    for l,r0 in factor(m^t):
     z=[0,0,0];z[h]=f;z[a]=l;z[b]=r0;G.append(z)
   assert len(G)==154 and tensor(G)=={(6*i+j,6*j+k,6*k+i)for i,j,k in product(range(6),repeat=3)}
   if not C['one-extra witness']:
    with Path('FMM-A2085-KW-one-extra-new-ray-r154-verified-F2.txt').open('x')as file:
     file.write('6 6 6 154\n')
     for z in G:file.write(' '.join(map(str,z))+'\n')
   C['one-extra witness']+=1
   break
  R.append(dict(axis=h,group_vectors=v,products=I,opposite_pair_intersections=[x,y],pair_options=[len(X)for X in d],found=bool(found)))
 print(C,'unique local pair banks',len(P),flush=True)
 with Path('FMM-A2085-KW-minimum-new-ray-activation-result.json').open('x')as file:json.dump(dict(source=p,counts=C,contacts=R),file,indent=2)
if __name__=='__main__':main()
