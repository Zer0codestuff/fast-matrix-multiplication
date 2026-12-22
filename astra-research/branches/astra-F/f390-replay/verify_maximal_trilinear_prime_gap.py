from pathlib import Path
from itertools import product
import json

root=Path(__file__).parent.parent
e1={}; e2={}
exec((root/'f389-replay/verify_multiway_prime_profile_compiler.py').read_text().split('case=[]; exch=0;')[0],e1)
exec((root/'f387-replay/verify_trilinear_CW_alternating_border.py').read_text().split('counts=dict(')[0],e2)
nonorth=e1['points_nonzero_matrix'];rank=e1['rank'];eye=e2['eye']
def tr(A):return [list(col)for col in zip(*A)]
def mp(A,B):
    Bt=tr(B)
    return [[sum(x*y for x,y in zip(row,col)) for col in Bt] for row in A]
def block(A,B,C,D):return [x+y for x,y in zip(A,B)]+[x+y for x,y in zip(C,D)]
checks=0; FF=[]; TI={}; programmable=0
for p,e,poly in [(2,1,(0,)),(3,1,(0,)),(5,1,(0,)),(7,1,(0,)),(11,1,(0,)),(2,2,(1,1)),(2,3,(1,1,0)),(3,2,(1,0))]:
    q=p**e; a=[[1-z for z in row] for row in nonorth(p,e,poly,3)];n=len(a);w=2*n
    I=eye(n);J=[[1]*n for _ in I];Z=[[0]*n for _ in I]
    assert all(sum(row)==q+1 for row in a)
    assert a==tr(a)
    A2=mp(a,a);assert all(A2[i][j]==q*int(i==j)+1 for i,j in product(range(n),repeat=2))
    E=eye(w);M=block(I,a,Z,I);Q=block(a,J,Z,I)
    C=mp(tr(M),Q)
    D=[[C[j][i]-C[i][j] for j in range(w)] for i in range(w)]
    for i,j in product(range(w),repeat=2):
        assert D[i][j]==(q if j==i+n else -q if i==j+n else 0)
        checks+=1
    assert all(z in (0,1) for X in (E,M,Q) for r in X for z in r)
    for ell in sorted({p,2,3,5,7,11,13}):
        assert rank(M,ell)==w and rank(D,ell)==(0 if ell==p else w)
        if q<=4:
            e2['P']=ell
            G=e2['skew']((w,w,w),{(0,1):E,(0,2):Q,(1,2):M})
            assert rank(G,ell)==2*w+(0 if ell==p else w)
        if (q,ell) in {(2,2),(2,3),(3,3),(3,2)}:
            QM=block(a,[[-q*x for x in row] for row in I],Z,I)
            ms,ss,U,F,H=e2['construct']((w,w,w),w,E,QM,E)
            assert ms==0 and ss==(0 if ell==p else w//2)
            TI[f'q{q}-p{ell}']=e2['tape']((w,w,w),{(0,1):E,(0,2):QM,(1,2):E},U,F,H)
    FF.append(dict(q=q,width=w,selected_border=w+2,other_border=3*w//2+2))
for B in ({2:2,3:1,5:4},{3:2,13:2},{7:3,17:1,19:1},{2:5}):
    U=e1['byblock']([[[int(i!=j)for j in range(p+1)]for i in range(p+1)]for p,m in B.items()for _ in range(m)])
    n=len(U);I=eye(n);Z=[[0]*n for _ in I]
    Q=block(I,U,Z,I);w=2*n;E=eye(w)
    for p in (2,3,5,7,11,13,17,19,23):
       e2['P']=p
       G=e2['skew']((w,w,w),{(0,1):E,(0,2):Q,(1,2):E})
       assert rank(G,p)==3*w-2*B.get(p,0)
       programmable+=1
r=dict(status='PASS',exact_unimodular_skew_integer_entries=checks,finite_fixtures=FF,complete_Laurent_coefficient_replays=TI,programmable_trilinear_prime_replays=programmable)
Path(__file__).with_name('result.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))

