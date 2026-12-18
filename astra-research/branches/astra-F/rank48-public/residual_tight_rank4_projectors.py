#!/usr/bin/env python3
"""Exact characterization of 4 active rank-one directions via two commuting projectors."""
from residual_tight_rank4_sat import transform
from residual_structure import slices,choose_comb,mat_trans,mapx,rank,xor_words
from find_rank3_completion import system,solve
from pathlib import Path
import itertools,json,sys
D=Path(__file__).resolve().parent
def prod(A,B):return [xor_words(B[i] for i in range(len(B)) if x>>i&1) for x in A]
def inv(A):
    B=system(A)
    return [solve(B,1<<i) for i in range(len(A))]
def add(A,B):return [x^y for x,y in zip(A,B)]
def diag(X):return [1<<i if x else 0 for i,x in enumerate(X)]
def main(n):
    R=json.loads((D/(n+'_residual_8cube.json')).read_text())['residual']
    T,f=transform([x%2 for x in R]);S=slices(T,2)
    A,B=[choose_comb(S,x) for x in (2,4)]
    assert rank(A)==rank(B)==8
    U=inv(A);V=inv(B)
    assert prod(U,A)==prod(V,B)==[1<<i for i in range(8)]
    QA,QB=[[x&15 for x in W[:4]] for W in (U,V)]
    P=[list(X) for X in itertools.product(range(16),repeat=4) if rank(X)==2 and prod(X,X)==list(X)]
    assert len(P)==560
    def allowed(Q):return [e for e in P if prod(prod(e,Q),e)==e]
    X,Y=map(allowed,(QA,QB))
    print('QA/QB',QA,QB,'projectors',len(X),len(Y),flush=True)
    count=[0,0,0];E=[]
    for a,b in itertools.product(X,Y):
        c=prod(a,b)
        if c!=prod(b,a):continue
        r=rank(c);count[r]+=1;E.append([a,b,r])
    print('commuting projector pairs by joint active dimension',count,flush=True)
    data={'QA':QA,'QB':QB,'projector_counts':[len(X),len(Y)],'joint_counts':count,'projector_pairs':E}
    (D/(n+'_tight160_projector_pairs.json')).write_text(json.dumps(data,separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201')
