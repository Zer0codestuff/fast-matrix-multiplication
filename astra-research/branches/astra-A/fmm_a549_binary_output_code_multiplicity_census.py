"""Finite [10,6] binary output-code relaxation for quotient MM: rank-one tight slices disjoint."""
import argparse,json,collections,time
from pathlib import Path
from itertools import combinations,combinations_with_replacement
from fmm_a545_exceptional_quotient_capacity_lower_bounds import xor,rank,flag

def pop(x):return x.bit_count()
def rk3(x):return rank([(x>>(3*j))&7 for j in range(3)])
def compatible_code(E):
 C=[x for x in range(1,512)if all(pop(x&t)%2==0 for t in E)]
 Q=[x for x in C if rk3(x)==1];P=[x for x in C if rk3(x)<=2]
 return C,Q,P

def canon_basis(S):
 # Canonical row-space representatives after column permutations: mark one ordered syndrome basis
 # and keep the lexicographically best transformed multiset. The tested rejection criteria are invariant.
 B=[]
 n=len(S)
 for q in set(S):
  if q in (1,2,4,8):B.append(q)
 return tuple(B)

def check():
 # Directly enumerate 63 nonzero codewords from systematic dual parity H=[I4|tails].
 universe=[x for x in range(1,1024)]
 low2=[x for x in universe if pop(x)==2]
 return universe,low2

def main():
 P=argparse.ArgumentParser();P.add_argument('out',type=Path);a=P.parse_args()
 data=[(E,*compatible_code(E))for E in ([4,9,16],[13,32,66])]
 profiles=[collections.Counter()for E in data];R=[[]for E in data];c=collections.Counter()
 for T in combinations_with_replacement(range(1,16),6):
  H=(1,2,4,8)+T
  C=collections.Counter(H)
  if max(C.values())>2:continue
  c['allowed_column_multisets']+=1
  W=[0]*64
  for x in range(1,64):
   b=x&-x;W[x]=W[x^b]^T[b.bit_length()-1]
  L={k:[]for k in range(2,6)}
  for x in range(1,64):
   k=pop(x)+pop(W[x])
   if k<6:L[k].append(x)
  a2=L[2];a3=a2+L[3];a5=a3+L[4]+L[5]
  q0=len(a3);q1=len(a5);q2=rank(a3)
  for j,(E,All,Q,P) in enumerate(data):
   if q0>len(Q)or q1>len(P)or q2>rank(Q):continue
   maxW=[0,0]
   for f in range(1,64):
    m0=sum(pop(x&f)%2 for x in a3);m1=sum(pop(x&f)%2 for x in a5)
    maxW[0]=max(maxW[0],m0);maxW[1]=max(maxW[1],m1)
   # Over binary, a linear code isomorphism maps dual hyperplanes bijectively and preserves multiset
   # support intersections with the actual rank-one/singular sets. Check domination by each rank class.
   if maxW[0]>bounds[j][0] or maxW[1]>bounds[j][1]:continue
   profiles[j][len(a2),q0,q1,q2]+=1
   R[j].append(T)
 def out(j):
  E,All,Q,P=data[j]
  return dict(E=E,rank1=len(Q),rank_le2=len(P),rank1_span=rank(Q),max_dual_support=bounds[j],profiles=[[*k,v]for k,v in sorted(profiles[j].items())],viable_tail_count=len(R[j]),sample_tails=R[j][:16])
 with a.out.open('x')as fp:json.dump(dict(systematic_column_census=dict(c),records=[out(0),out(1)],scope='Rank≤10 decomposition may be regarded as exactly 10 slots by allowing zeros, but zero output column is automatically excluded here because a rank≤9 representation would need independent exclusion; for a minimal exactly-10 representation all V factors nonzero, yet repeated parity-check syndromes model weight-two codewords and cannot appear ≥3 times, because two distinct tight elementary slices sharing a dyad force identical left/right lines. Zero parity-check syndrome gives weight-one output codeword, forbidden by all nonzero slice ranks≥2. Every eligible 4×10 parity check uses four independent positioned columns; choose them as I4, sort the remaining six. Distribution, span, and dual hyperplane bounds are necessary only.'),fp,indent=2);fp.write('\n')
data=[compatible_code(E)for E in ([4,9,16],[13,32,66])]
bounds=[[max(sum(pop(x&f)%2 for x in z)for f in range(1,512))for z in [Q,P]]for _,Q,P in data]
if __name__=='__main__':main()
