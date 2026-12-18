#!/usr/bin/env python3
"""Embed a verified integer residual rank17 scheme and frozen32; export exact rank49 FMMQ1."""
from residual_binary_rank_lift import *
from verify_residual_rational_curve import fmmrow
import gzip
from math import gcd
from fractions import Fraction as F
def main(name,path,tag=""):
    R=json.loads((D/(name+'_residual_8cube.json')).read_text())
    X=json.loads(path.read_text())['factors']
    assert len(X)==17 and all(type(x)is int for t in X for f in t for x in f)
    assert evaluate(X)==R['residual']
    Y=[[[sum(c*d for c,d in zip(r,f)) for r in R['ambient_integer_embeddings'][m]] for m,f in enumerate(row)] for row in X]
    FF=[[[int(x) for x in f] for f in row] for row in R['frozen_tensor_factorization']]
    # Keep frozen terms in native slots; put the new 17 in residual slots + final slot.
    Z=[None]*49
    for i,t in zip(R['frozen_ids'],FF):Z[i]=t
    for i,t in zip(R['residual_ids']+[48],Y):Z[i]=t
    assert all(t is not None for t in Z)
    P0=[0]*4096
    for A,B,C in Z:
        for i,j,k in product(range(16),repeat=3):
            P0[256*i+16*j+k]+=A[i]*B[j]*C[k]
    P1=[0]*4096
    for a,b,c in product(range(4),repeat=3):P1[256*(4*a+b)+16*(4*b+c)+(4*c+a)]=1
    assert P0==P1
    R={'source':name,'rank':len(Z),'ring':'Z','frozen_ids':R['frozen_ids'],'factors':Z,
       'coefficient_max_abs':max(abs(x) for t in Z for f in t for x in f),'nonzeros':sum(bool(x) for t in Z for f in t for x in f),
       'exact_equations':len(P0),'residual_equations':512}
    p=D/(name+'_verified_anchored_integer_rank49'+tag)
    (D/(p.name+'.json')).write_text(json.dumps(R,separators=(',',':'))+'\n')
    with gzip.open(str(p)+'_FMMQ1.txt.gz','wt') as f:
        f.write('FMMQ1 4 4 4 49\n')
        for t in Z:f.write(fmmrow([[F(x) for x in q] for q in t],F(1))+'\n')
    print('VERIFIED rank49 integer; coefficient max',R['coefficient_max_abs'],'nonzeros',R['nonzeros'],'equations',R['exact_equations'],flush=True)
if __name__=='__main__':main(sys.argv[1],Path(sys.argv[2]),sys.argv[3] if len(sys.argv)>3 else '')
