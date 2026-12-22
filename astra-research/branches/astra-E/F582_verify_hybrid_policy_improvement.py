from fractions import Fraction as Q
from itertools import product
from random import Random
import json

# Row = (floor price, optional macro beta, alpha, t).
stop=(Q(3),None,None,None)
rng=Random(582)

def lin(rows,b):
    v=[list(row)+[rhs] for row,rhs in zip(rows,b)]
    n=len(v)
    for k in range(n):
        r=next((i for i in range(k,n) if v[i][k]),None)
        if r is None:return None
        v[r],v[k]=v[k],v[r]
        t=v[k][k];v[k]=[x/t for x in v[k]]
        for i in range(n):
            if i==k:continue
            t=v[i][k]
            if t:v[i]=[x-t*y for x,y in zip(v[i],v[k])]
    return tuple(row[-1] for row in v)

def value(policy):
    n=len(policy)
    values=[]
    for active in product(*[(0,1) if r[1] is not None else (0,) for r in policy]):
        mat=[[Q(int(i==j)) for j in range(n)] for i in range(n)]
        rhs=[]
        for i,((floor,beta,alpha,t),active_i) in enumerate(zip(policy,active)):
            if active_i:
                rhs.append(beta);mat[i][t]-=alpha
            else:
                rhs.append(floor)
        x=lin(mat,rhs)
        if x is None:continue
        if all(x[i]>=r[0] and (r[1] is None or x[i]>=r[1]+r[2]*x[r[3]]) for i,r in enumerate(policy)):
            values.append(x)
    return min(values,key=sum)

stats={}
for trial in range(256):
    menus=[(stop,*[(Q(rng.randrange(2,7),2),Q(rng.randrange(0,8),4),
                    rng.choice((Q(1,2),Q(1,3),Q(2,3))),rng.randrange(3))
                   for j in range(2)]) for i in range(3)]
    p=[stop]*3
    steps=0
    while True:
        u=value(p)
        cand=next(((i,r) for i in range(3) for r in menus[i]
                   if r[0]<u[i] and (r[1] is None or r[1]+r[2]*u[r[3]]<u[i])),None)
        if cand is None:break
        i,r=cand;p[i]=r;z=value(p);steps+=1
        assert all(a<=b for a,b in zip(z,u)) and z[i]<u[i]
        assert steps<27
    allvals=[value(x) for x in product(*menus)]
    truth=tuple(min(x[i] for x in allvals) for i in range(3))
    assert u==truth,(menus,u,truth)
    stats[steps]=stats.get(steps,0)+1
# Exact spectral radius of the 2-state equal-offdiagonal closed fixture.
M=((Q(0),Q(7,8)),(Q(7,8),Q(0)))
assert M[0][1]*M[1][0]<1 and M[0][1]>0 and M[1][0]>0
print(json.dumps({'menus_checked':256,'exhaustive_policies':256*27,
                  'improvement_step_histogram':stats,
                  'two_phase_closed_fixture_rho':'7/8'},indent=2))
