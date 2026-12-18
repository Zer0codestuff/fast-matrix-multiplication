"""Tangency screen for 6 nonintegrals of total deficit through 9."""
from pathlib import Path
from itertools import product
import contextlib,io,json
with contextlib.redirect_stdout(io.StringIO()):
 from packet_six_tangent_rank import projective,echelon,is1
D=json.load(open('packet_12_residue_result.json'))
out=[]
for q in D['rows'][1:]:
    B=q['L'][1]
    n,m=q['dims'][2],q['dims'][0];L=B['R'];r=len(L)
    records=[]
    for p in projective(r):
        U=tuple(sum(a*b for a,b in zip(p,col))%3 for col in zip(*L))
        if not is1(U,n,m):continue
        i,j=divmod(next(k for k,a in enumerate(U) if a),m)
        z=U[i*m+j]
        alpha=[U[k*m+j]*z%3 for k in range(n)]
        gamma=[U[i*m+k]*z%3 for k in range(m)]
        def quotient(x):
            return tuple((x[a*m+b]-alpha[a]*x[i*m+b]-gamma[b]*x[a*m+j]
                +alpha[a]*gamma[b]*x[i*m+j])%3
                for a,b in product(range(n),range(m)) if a!=i and b!=j)
        pr=echelon([quotient(z) for z in L])
        records.append(dict(rank_one_coordinates=p,ambient_basis=U,tangent_intersection_dim=r-len(pr)))
    result=dict(ids=q['ids'],residue_B_rank=r,rank1_span=B['rank1_span'],
        records=records,max_tangent_intersection_dim=max(x['tangent_intersection_dim'] for x in records))
    out.append(result)
    print(q['ids'],result['max_tangent_intersection_dim'],[p['tangent_intersection_dim'] for p in records])
Path('packet_12_residue_tangent_floor_result.json').write_text(json.dumps(dict(source=D['sha'],rows=out),indent=2)+'\n')
