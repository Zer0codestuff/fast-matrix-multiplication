#!/usr/bin/env python3
"""Rank witnesses for generic null directions in the mixed constant-cost branches."""
from pathlib import Path
src=Path('verify_D799_pure_direction_blowup_rank.py').read_text().split('R=Random')[0]
exec(src)
stats=[]
for case in [1,3]:
    al=[1,-1,2,-3,1,4]
    b0=[-2,3,1]
    a0=[1,3,-2] if case==3 else [0]*3
    if case==3:b0=[1,1,1]
    phi=[[al[i]+a0[e] for i in range(6)] for e in range(3)]
    psi=[[b0[e] for i in range(6)] for e in range(3)]
    out=mat(phi)
    GG=[]
    for a,i,h in product(range(3),range(6),range(3)):
        u=[sum(psi[b][j]*DS[6*b+i][x]*DU[a][j][h][y]
               for b,j in product(range(3),range(6)))%p for x,y in FQ]
        GG.append(u)
    inn=nmod_mat(list(map(list,zip(*GG))),p)
    BF=[tuple(int(out[i,j]) for j in range(54))+tuple(int(inn[i,j]) for j in range(54))
                                              for i in range(len(FQ))]
    r=nmod_mat(BF,p).rank()
    print(case,r,flush=True)
    stats.append(dict(case=case,prime=p,rank=r,phi=phi,psi=psi))
Path('verify-D800-mixed-directions-blowup-rank.json').write_text(json.dumps(stats,indent=2)+'\n')
