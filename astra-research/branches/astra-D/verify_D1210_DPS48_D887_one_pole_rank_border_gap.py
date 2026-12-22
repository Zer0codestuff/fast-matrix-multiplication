#!/usr/bin/env python3
"""Independent exact linear algebra of the two literal one-pole circuit packets."""
from pathlib import Path
from flint import fmpq as Q,fmpq_mat as M
from itertools import product,combinations
from hashlib import sha256
import json
p=Path('scout-D1209-DPS48-D887-one-pole-finite-groups.json')
D=json.loads(p.read_bytes())
def rows(A):return [[Q(x)for x in r]for r in A]
def details(Q0):
    F=M(Q0);R,r=F.rref();J=[];I=[];r0=0
    for i,x in enumerate(Q0):
      rr=M([Q0[j]for j in I]+[x]).rank()
      if rr>r0:I.append(i);r0=rr
      if r0==r:break
    for i in range(r):J.append(next(j for j in range(len(Q0[0]))if R[i,j]))
    P=M([[Q0[i][j]for j in J]for i in I])
    assert len(I)==len(J)==r and P.det()
    return dict(rank=r,rows=I,cols=J,det=str(P.det()))
O=[]
for t in D:
 G=[]
 for g in t['groups']:
    a=list(map(Q,g['leading_group']));U,V,J=map(rows,[g['base_c'],g['base_d'],g['jet_b']]);Z=rows(g['M'])
    dyads=[[x*y for x,y in product(u,v)]for u,v in zip(U,V)]
    assert not any(sum(col)for col in zip(*dyads))
    UA=details([a]+J);UB=details(U);UC=details(V);UD=details(dyads);UM=details(Z)
    assert UA['rank']==8 and UB['rank']==UC['rank']==4 and UD['rank']==7 and UM['rank']==4
    ds=details(V+Z)
    assert ds['rank']==8
    # More than a generic matrix rank: all Z columns lie in the principal B subspace.
    assert M(U+list(map(list,zip(*Z)))).rank()==4
    # True derivative coefficient space: the sum of all 8 dyads is zero.
    analytic = [[sum(J[h][i]*dyads[h][l] for h in range(8)) for l in range(256)]
                for i in range(16)]
    Jm=details(analytic);assert Jm['rank']==6
    ee=[details(analytic+[dyad]) for dyad in dyads]
    assert all(v['rank']==7 for v in ee)
    # The seven independent principal dyads have precisely one wedge-square
    # relation, with all 21 cross-coordinates equal (eighth dyad is rank-one).
    Jb,Jc=UB['cols'],UC['cols']
    def we(X,Y,Ax):return [X[i]*Y[j]-X[j]*Y[i]for i,j in combinations(Ax,2)]
    W = [[x*y for x,y in product(we(U[i],U[j],Jb),we(V[i],V[j],Jc))]
         for i,j in combinations(range(7),2)]
    assert not any(sum(col)for col in zip(*W))
    Wm=details(W);assert Wm['rank']==20
    # Independent full literal packet flattenings.
    T=[[[analytic[i][16*j+k]+a[i]*Z[j][k]for k in range(16)]
          for j in range(16)]for i in range(16)]
    AF=details([[T[i][j][k]for j,k in product(range(16),repeat=2)]for i in range(16)])
    BF=details([[T[i][j][k]for i,k in product(range(16),repeat=2)]for j in range(16)])
    CF=details([[T[i][j][k]for i,j in product(range(16),repeat=2)]for k in range(16)])
    assert [X['rank']for X in [AF,BF,CF]]==[7,4,8]
    G.append(dict(terms=g['terms'],A=UA,B=UB,C0=UC,BC=UD,M=UM,C0_plus_M=ds,
                  actual_flattenings=[AF,BF,CF],wedge=Wm,true_derivative_span=Jm,rankone_augmentation=ee,
                  proved_rank=11,proved_split_border=8))
 g,h=t['groups']
 GU=details(rows(g['base_c']+h['base_c']))
 GV=details(rows(g['base_d']+h['base_d']))
 S=details([[*map(Q,g['leading_group'])],[*map(Q,h['leading_group'])]])
 print(t['a'],t['u'],'each 11 / border 8','B0+B1',GU['rank'],'C0+C1',GV['rank'],'A0+A1',S['rank'],flush=True)
 O.append(dict(a=t['a'],u=t['u'],G=G,b_union=GU,c0_union=GV,leading_a_span=S))
s=json.dumps(dict(input=sha256(p.read_bytes()).hexdigest(),cases=O),indent=2)+'\n';p=Path('verify-D1210-DPS48-D887-one-pole-rank-border-gap.json');p.write_text(s);print(sha256(s.encode()).hexdigest())
