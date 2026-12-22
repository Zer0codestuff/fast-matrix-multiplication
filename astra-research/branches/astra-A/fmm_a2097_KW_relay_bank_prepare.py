"""A2097: genuinely new h-ray relays in the full matrix-bank walk."""
from pathlib import Path
from itertools import combinations
from collections import defaultdict,Counter
import json
from fmm_a2082_KW_delocalized_matrix_bank_walk import main as old
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2017_KW25_binary_pin_frontier import enc
from fmm_a2063_KW_two_plus_four_packet_circuits import span
from fmm_a2070_KW_two_relation_balanced_rank_sieve import grouped,circuits
from fmm_a2073_KW_longer_relation_planes import longer
from fmm_a1992_KW_rank153_F2_mod4_audit import inds

def main():
 p,F=next(load());F=list(map(enc,F))
 Z=json.load(open('FMM-A2052-KW-nonuniform-all-field-flip-certificate-result.json'));M={}
 for q,I in enumerate(Z['packets']):
  for i in I:M[i]=q
 B=[[span([F[I[i]][h]for i in Z['bases'][q][h][0]])for h in range(3)]for q,I in enumerate(Z['packets'])]
 A=json.load(open('FMM-A2063-KW-two-plus-four-packet-contact-result.json'))['supports']
 V={h:Counter()for h in range(3)}
 for o in A:
  for t in o['contacts']:
   V[t['axis']][t['intersection']]+=2 if len(o['products'])==153 else 1
 with Path('FMM-A2097-KW-relay-bank-seed.txt').open('x')as file:
  file.write('3\n')
  for h in range(3):
   a,b=(h+1)%3,(h+2)%3
   Y=grouped(F,h);U={v for v,m,I in Y};Y +=[(v,0,[])for v,c in V[h].most_common(24)if v not in U]
   R=len(grouped(F,h))
   C,D=longer([v for v,m,I in Y[:R]],6)
   X=circuits([v for v,m,I in Y])
   N=[j for j in X if j>>R]
   A=[*C,*D,*N]
   print(h,'native',R,'relays',len(Y)-R,'relay exact short circuits',len(N),flush=True)
   file.write(' '.join(map(str,(h,len(Y),len(A),R)))+'\n')
   for v,m,I in Y:
    if I:
     q=M[I[0]];assert all(M[i]==q for i in I);U,W=B[q][a],B[q][b]
    else:U,W=[],[]
    row=[(m>>(36*i))&((1<<36)-1)for i in range(36)]
    file.write(' '.join(map(str,(v,*row,len(U),len(W),*U,*W)))+'\n')
   for x in A:
    j=sorted(inds(x))
    file.write(' '.join(map(str,(len(j),*j)))+'\n')
if __name__=='__main__':main()
