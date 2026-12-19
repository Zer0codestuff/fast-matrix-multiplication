"""Recognize the complete 35-packet as a true ternary direct sum and prove the helper rank five."""
from pathlib import Path
from itertools import product
import argparse,json,collections
import sympy as sp
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add
from fmm_a524_full_seam_packet_saturated_cover import compress,cv,xor
from fmm_a498_exact_offdiagonal_grade_lifts import word
from fmm_a495_native_escape_depth_two_three_independent import eliminate,normal
from fmm_a492_verified_mixed_bridge_seed_generator import coeff

def qb(T):
 B=sp.Matrix.hstack(*(sp.Matrix(t)for t in T));r=B.rref()[1];C=B[:,r];I=C.T.rref()[1];Y=C[I,:].inv()*B[I,:];assert C*Y==B;return Y

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('base',type=Path);p.add_argument('out',type=Path);a=p.parse_args();d=json.loads(a.source.read_bytes());T=json.loads(a.base.read_bytes());O=list(next(iter(read(a.base))));C=d['results'][0]['components'];P=[q['old_indices']for q in C];assert sorted(map(len,P))==[5,15,15];
 qb0=[[sp.Matrix([T[k][i]for i in J]).rank()for k in 'uvw']for J in P];qb1=[sp.Matrix([T[k][i]for J in P for i in J]).rank()for k in 'uvw'];
 r0=[[len(eliminate(O[j][k]for j in I))for k in range(3)]for I in P];r1=[len(eliminate(O[j][k]for I in P for j in I))for k in range(3)];assert r0==[[4,3,4],[6,9,6],[6,9,6]] and r1==[16,21,16];assert qb0==[[5,3,4],[6,9,6],[6,9,6]] and qb1==[17,21,16]
 C0=[compress([O[j][k]for j in P[0]])for k in range(3)];A=[tuple(cv(O[j][k],C0[k][1])for k in range(3))for j in P[0]];Y=[xor(word(u,w,4)for u,v,w in A if v>>j&1)for j in range(3)];D=[word(u,w,4)for u,w in product(range(1,16),repeat=2)];B=eliminate(Y);K=collections.defaultdict(list)
 for v in D:K[normal(v,B)].append(v)
 assert len(B)==3 and len(eliminate(K[0]))<3 and all(len(eliminate(K[q]+K[0]))<4 for q in K if q);
 G=dict(flattening_Q=5,mode='u',reason='five helper WU, UV, and VW pair columns are independent already over F2, hence Q, so actual modal ranks equal factor ranks')
 for i,j in [(0,1),(1,2),(2,0)]:assert len(eliminate(word(O[z][i],O[z][j],[49,63,63][i])for z in P[0]))==5
 R=dict(source=str(a.source),base=str(a.base),summands=P,dims_q=qb0,direct_total_q=qb1,dims_F2=r0,direct_total_F2=r1,helper_rank_F2=5,helper_rank_Q=5,binary_target_rank=len(B),binary_rankone_atoms=len(D),binary_quotient_labels=len(K),proof_Q=G,rank_additivity_source='https://arxiv.org/abs/1902.06582',additivity='The any-field rank≤concise dimension+2 case applies to the authentic rank5 concise helper (dimension4). Therefore R(packet35)=5+R(two independent original MM(3,2,3) cores), over F2 and Q. In particular no helper interaction alone can save a product. The core-pair additivity at rank30 is a distinct unresolved question here.',scope='All three joint modal ranks equal sums. F2 helper rank≤4 is excluded over all 225 possible compact pair dyads by exact 0/1-dimensional quotient lifts. Q rank≤4 impossible by actual five-dimensional U flattening. Upper rank5 is original five products. No assumption of general additivity.'),
 print(R[0]['dims_F2'],R[0]['dims_q'],R[0]['helper_rank_F2'],R[0]['helper_rank_Q'],R[0]['proof_Q'],flush=True)
 with a.out.open('x')as fp:json.dump(R[0],fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
