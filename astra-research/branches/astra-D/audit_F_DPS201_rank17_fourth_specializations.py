"""Look for exact rational/integer points on the fourth formal slice via 2–11 adic evaluation."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
from collections import Counter
import json
from audit_F_DPS201_rank17_implicit_guess import numseries
from packet_18_exact_segre_locus import reconstruct
from invariant_gauge import norm

def evaluate(V):
    Z=[Q(0)]*512
    for A,B,C in V:
        for i,j,k in product(range(8),repeat=3):
            Z[(i*8+j)*8+k]+=A[i]*B[j]*C[k]
    return Z

def main():
    F=numseries()
    expected=json.load(open('../astra-F/rank48-public/4x4x4_48_201_residual_8cube.json'))['residual']
    names=list(F)
    p0=max(len(c) for c in F.values())
    assert all(x.denominator==1 for c in F.values() for x in c)
    V=[list(map(int,F[x])) for x in names]
    Y=[]
    for p in (2,3,5,7,11):
        M=p**p0
        for a in range(-9,10):
            if not a:continue
            u=a*p
            U=[]
            PP=[pow(u,i,M) for i in range(p0)]
            rr=[]
            for C in V:
                z=sum(q*c for q,c in zip(PP,C))%M
                rr.append(reconstruct(z,M))
            if any(w is None for w in rr):continue
            W=[[rr[i*24+k*8:i*24+(k+1)*8] for k in range(3)] for i in range(17)]
            d=sum(x!=y for x,y in zip(evaluate(W),expected))
            ip=sum(norm([[(j,x) for j,x in enumerate(f) if x] for f in t],Q(1))[0].denominator==1 for t in W)
            o=dict(prime=p,parameter=8*u,exact_mismatches=d,integer_terms=ip,max_den=max(x.denominator for x in rr))
            if not d:
                o['factors']=[[[str(x) for x in f] for f in t] for t in W]
                print('exact point',p,8*u,ip,flush=True)
            Y.append(o)
    stats=dict(tested=5*18,consistent_candidates=len(Y),exact=sum(r['exact_mismatches']==0 for r in Y),rows=Y)
    Path('audit_F_DPS201_rank17_fourth_specializations_result.json').write_text(json.dumps(stats,indent=2)+'\n')
    print({k:v for k,v in stats.items() if k!='rows'},flush=True)
if __name__=='__main__':main()
