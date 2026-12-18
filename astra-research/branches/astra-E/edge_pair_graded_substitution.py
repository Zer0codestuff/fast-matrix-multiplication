"""Exact lower bound on graded cyclic edge-pair decompositions."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
from edge_pair_abstract import TR
from rankone_slice_locus_packets import kernel,exact_rows
HERE=Path(__file__).resolve().parent

def run():
    # Project to degree one in the six special labels and put that label first.
    m=7;k0=6
    M=[[[F(0) for _ in range(m)] for _ in range(m)] for _ in range(k0)]
    R=[]
    for A in TR:
        r=[]
        for j in range(3):
            u,v,w=A[j:]+A[:j];B=v[:m];C=w[:m]
            if not any(u[m:]):continue
            for k,g in enumerate(u[m:]):
                if g:
                    for p,q in product(range(m),repeat=2):M[k][p][q]+=g*B[p]*C[q]
                    r.append((k,B,C,g))
        R.append(r)
    terms=[t for L in R for t in L];assert len(terms)==8;singles=[]
    for k in range(4):
        (_,b,c,s),=[t for t in terms if t[0]==k];singles.append((b,c))
    all=[];out=None
    for bit in product((0,1),repeat=4):
        U=kernel([b for z,(b,c) in zip(bit,singles) if z==0],m)
        V=kernel([c for z,(b,c) in zip(bit,singles) if z==1],m)
        for t in (0,1,-1,2,-2):
            Z=[[sum(a[p]*(M[4][p][q]+t*M[5][p][q])*b[q] for p,q in product(range(m),repeat=2)) for b in V] for a in U]
            r=len(exact_rows(Z)[0]);all.append((bit,t,r))
            if r==4:out=(bit,t,Z);break
        if out:break
    print('best',max(x[2] for x in all),[(x[0],x[1]) for x in all if x[2]==max(y[2] for y in all)][:8],flush=True)
    obj=dict(shape=(6,7,7),upper=8,search=all,lower=4+max(x[2] for x in all))
    if out:
        x,t,Z=out;obj['witness']=dict(project_kills=x,pencil_coordinate=t,matrix=[[str(a) for a in z] for z in Z])
    (HERE/'abstract-edge-pair-graded-interaction-rank.json').write_text(json.dumps(obj,indent=2))
if __name__=='__main__':run()
