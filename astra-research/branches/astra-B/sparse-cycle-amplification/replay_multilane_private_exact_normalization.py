#!/usr/bin/env python3
"""Finite controls for projected square/cube and exact-lift rank lower."""
from itertools import product, permutations
from random import Random
from pathlib import Path
import json

mods=(None,2,3,5,7,11,101)
rnd=Random(6018275)
ans={}
for m in mods:
    red=lambda x:x if m is None else x%m
    checked=[0,0,0,0]
    for _ in range(120):
        w=rnd.randrange(3,8)
        u=[rnd.randrange(-5,6) for i in range(w)]
        v=[rnd.randrange(-5,6) for i in range(w)]
        X=[[red(a*b) for b in v] for a in u]
        diag=[X[i][i] for i in range(w)]
        for a,b,c in permutations(range(w),3):
            sq=(diag[b]-diag[a])*(diag[c]-diag[a])-X[b][c]*X[c][b]+X[a][b]*X[b][a]+X[a][c]*X[c][a]
            cu=sq*(diag[a]-diag[b])+X[a][b]*X[b][a]*(diag[a]-diag[c])+X[a][b]*X[b][c]*X[c][a]
            assert red(sq-diag[a]**2)==0
            assert red(cu-diag[a]**3)==0
            checked[0]+=2
            # arbitrary i,j coordinates, including coincident index with beta's diagonal.
            a1,b1=rnd.sample(range(w),2)
            aux=next(t for t in range(w) if t not in (a1,b1))
            if a not in (a1,b1):projprod=X[a1][a]*X[a][b1]
            else:projprod=(diag[a]-diag[aux])*X[a1][b1]+X[a1][aux]*X[aux][b1]
            assert red(projprod-diag[a]*X[a1][b1])==0
            def diagprod(j):
                return sq if j==a else X[a][j]*X[j][a]
            assert red(diagprod(a1)-diagprod(b1)-diag[a]*(diag[a1]-diag[b1]))==0
            checked[1]+=2
            if m:
                alpha=rnd.randrange(m)
                mii=red(diag[a]-alpha)
                powp=(pow(red(sq),(m-3)//2,m)*red(cu))%m if m%2 else red(sq)
                assert (powp-pow(mii,m,m))%m==alpha
                checked[2]+=1
            L=red(X[a][b]+X[b][c]+diag[a]-diag[c])
            P=red(diag[a]*L);Q=red(sq)
            assert red(P**2-Q*L**2)==0
            if L==0:assert P==0
            checked[3]+=1
    ans[str(m)]=dict(square_cube=checked[0],degree2_projected_products=checked[1],
                    frobenius=checked[2],quartic=checked[3])

for S in (3,4):
    assert S+2*(4-S)<6  # combined left/right ranks opposite a 3+ supported row
out=dict(per_coefficient_domain=ans,small_support_excluded=(3,4),
         total_checks=sum(sum(a.values()) for a in ans.values()))
Path(__file__).with_name('MULTILANE-PRIVATE-EXACT-ALL-FIELDS-NORMALIZATION-REPLAY.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))

