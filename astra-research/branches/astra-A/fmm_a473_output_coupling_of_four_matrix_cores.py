"""Exact output-space linking maps between the four 15-term matrix-multiply cores."""
from pathlib import Path
from itertools import combinations
import argparse,json,collections
from fmm_a384_dyad_dictionary_bruteforce_audit import pos,add,in_span

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args();Z=json.loads(a.source.read_bytes());C=Z['cores'];assert len(C)==4 and all(q['mode_permutation'][1]==1 for q in C);A=[q['lift_columns'][1]for q in C];assert all(len(U)==9 for U in A)
 def rank(L):
  B={}
  for x in L:add(B,x,0)
  return len(B)
 def reps(B,x):
  h=0
  while x:
   i=(x&-x).bit_length()-1
   if i not in B:return None
   y,t=B[i];x^=y;h^=t
  return h
 def reindex(L,transpose):
  return [sum((v>>(3*(j%3)+j//3)&1)<<j for j in range(9))for v in L]if transpose else L
 def kron_rank(A):
  R=[]
  for i0 in range(3):
   for i1 in range(3):
    R.append(sum(((A[3*i1+j1]>>(3*i0+j0))&1)<<(3*j0+j1)for j0 in range(3)for j1 in range(3)))
  return rank(R)
 fin=rank([v for R in A for v in R]);maps=[]
 for ext in range(4):
  I=[j for j in range(4)if j!=ext];B={};
  for k,j in enumerate(I):
   for i,v in enumerate(A[j]):add(B,v,1<<(9*k+i))
  C0=[reps(B,v)for v in A[ext]];
  if any(v is None for v in C0):maps.append(dict(external=ext,others=I,rank_others=len(B),outside_count=sum(x is None for x in C0)));continue
  S=[]
  for k,j in enumerate(I):
   T=[x>>(9*k)&511 for x in C0];S.append(dict(target=j,columns=T,rank=rank(T),kronecker_rank_in_coordinates=kron_rank(T),transpose_kronecker_rank=kron_rank(reindex(T,True))))
  maps.append(dict(external=ext,others=I,rank_others=len(B),outside_count=0,map_blocks=S))
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),slot_sets=[q['slots']for q in C],joint_mode_ranks=[rank([v for q in C for v in q['lift_columns'][q['mode_permutation'].index(i)]])for i in range(3)],output_rank=fin,triple_maps=maps,scope='Actual output factor spaces and linking linear maps of four canonical multiplication cores. Kronecker ranks are reshuffled coefficient ranks, computed in independently verified modal canonical coordinates. A Kronecker rank-one map means separable row/column transport; it says nothing by itself about a useful product-count reduction.'),f,indent=2);f.write('\n')
 print(dict(output_rank=fin,maps=[(q['external'],q['rank_others'],[(p['rank'],p['kronecker_rank_in_coordinates'],p['transpose_kronecker_rank'])for p in q.get('map_blocks',[])])for q in maps]),flush=True)
if __name__=='__main__':main()
