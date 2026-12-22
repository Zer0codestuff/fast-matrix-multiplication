#!/usr/bin/env python3
"""Certify the integer local reductions from 16 disjoint triples to one common tensor."""
from pathlib import Path
import numpy as np,json,hashlib
from sympy import Matrix,diag
from itertools import permutations,product
from verify_D873_DPS48_full_tangent import mod
def main():
 P=Path('verify-D1046-DPS48-all-ring-336-Eisenstein-block-tape.json');E=json.loads(P.read_text())
 X=np.array([A['integer_primitive_outer_maps']for A in E['all_primitive_outer_map_contents']],np.int64)
 Z=[X[:,a].transpose(0,2,1,3).reshape(48,4,64)if a<2 else X[:,a].transpose(0,3,1,2).reshape(48,4,64)for a in range(3)]
 def q(X):return Matrix(X.tolist())
 def text(A):return [[int(x)for x in r]for r in A.tolist()]
 def integer_scaling(A):
    for i,j in product(range(2),repeat=2):
       e=Matrix(2,2,[int((r,s)==(i,j))for r,s in product(range(2),repeat=2)])
       B=(A*Matrix(list(e))).reshape(2,2)
       if B==Matrix.zeros(2,2):continue
       if B.det()!=0:raise ValueError('not rank preserving')
       break
    # In vec(A) row-major, L*X*R is coefficient L_ia R_bj.
    T=Matrix(4,4,lambda i,j: A[2*(i//2)+(j%2), 2*(i%2)+(j//2)])
    assert T.rank()==1
    u=next(T[:,k]for k in range(4)if any(T[:,k]))
    from math import gcd
    d=gcd(*map(int,u));u=u/d
    k=next(i for i,v in enumerate(u)if v)
    v=T[k,:]/u[k];assert T==u*v
    L=u.reshape(2,2);R=v.reshape(2,2)
    assert all(w.q==1 for w in L) and all(w.q==1 for w in R)
    assert abs(L.det())==abs(R.det())==1
    assert all(A[2*i+j,2*k+l]==L[i,k]*R[l,j] for i,j,k,l in product(range(2),repeat=4))
    return L,R
 O=[]
 for s in open('D1048-cohort.out'):
   h=s.split(':')[0].split()
   if len(h)!=3:continue
   a,b,c=map(int,h)
   assert all(mod(Z[j][[a,b,c]].reshape(12,64)%1009,1009).rank()==12 for j in (0,1))
   M=q(np.r_[Z[2][a],Z[2][b]].T);C=q(Z[2][c].T)
   rows=list(M.T.rref()[1]);assert len(rows)==8
   Y=M[rows,:].inv()*C[rows,:];assert M*Y==C
   A=Y[:4,:];B=Y[4:,:];s=1 if A==B else -1;assert A==s*B
   F,G=integer_scaling(A)
   O.append(dict(slots=[a,b,c],third_left=text(F),third_right=text(G),second_sign=s,direct_input_mode_ranks=[12,12],output_mode_rank=8))
 assert len(O)==16 and sorted(t for d in O for t in d['slots'])==list(range(48))
 A=dict(construction='replace third products by (F A3)*(B3 G); flip output2 sign by integral input and output relabeling',
        packet='(A1 B1 + A3 B3, A2 B2 + A3 B3), all Ai and Bi are 2x2',
        rank_upper_without_compression=21,hypothetical_all_ring_20_gives_8x8_upper=320,
        source_block_sha=hashlib.sha256(P.read_bytes()).hexdigest(),triples=O)
 f=Path('verify-D1050-DPS48-canonical-16-MM2-triples.json');st=json.dumps(A,indent=2)+'\n';f.write_text(st)
 print(f,hashlib.sha256(st.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
