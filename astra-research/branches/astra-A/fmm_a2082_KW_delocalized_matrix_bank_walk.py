"""A2082 bank input: exact circuits + intrinsic packet factor spaces."""
from pathlib import Path
import json
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2017_KW25_binary_pin_frontier import enc
from fmm_a2063_KW_two_plus_four_packet_circuits import span
from fmm_a2070_KW_two_relation_balanced_rank_sieve import grouped
from fmm_a2073_KW_longer_relation_planes import longer
from fmm_a1992_KW_rank153_F2_mod4_audit import inds
def main():
 p,F=next(load());F=list(map(enc,F))
 Z=json.load(open('FMM-A2052-KW-nonuniform-all-field-flip-certificate-result.json'));M={}
 for q,I in enumerate(Z['packets']):
  for i in I:M[i]=q
 B=[[span([F[I[i]][h]for i in Z['bases'][q][h][0]])for h in range(3)]for q,I in enumerate(Z['packets'])]
 with Path('FMM-A2082-KW-delocalized-matrix-bank-walk-seed.txt').open('x')as file:
  file.write('3\n')
  for h in range(3):
   a,b=(h+1)%3,(h+2)%3
   Y=grouped(F,h);C,D=longer([v for v,m,I in Y],6)
   file.write(' '.join(map(str,(h,len(Y),len(C)+len(D))))+'\n')
   for v,m,I in Y:
    q=M[I[0]];assert all(M[i]==q for i in I);U,V=B[q][a],B[q][b]
    row=[(m>>(36*i))&((1<<36)-1)for i in range(36)]
    file.write(' '.join(map(str,(v,*row,len(U),len(V),*U,*V)))+'\n')
   for x in C+D:
    j=list(inds(x))
    file.write(' '.join(map(str,(len(j),*j)))+'\n')
if __name__=='__main__':main()
