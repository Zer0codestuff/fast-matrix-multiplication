from fractions import Fraction as F
from itertools import product, permutations
from pathlib import Path
import json

def rank(rows, p=None):
    rows=[list(row) for row in rows]; n=len(rows); k=0
    for j in range(len(rows[0])):
        i=next((i for i in range(k,n) if rows[i][j]),None)
        if i is None: continue
        rows[k],rows[i]=rows[i],rows[k]
        lead=pow(rows[k][j],-1,p) if p else 1/rows[k][j]
        rows[k]=[x*lead % p if p else x*lead for x in rows[k]]
        for a in range(k+1,n):
            u=rows[a][j]
            rows[a]=[(x-u*y)%p if p else x-u*y for x,y in zip(rows[a],rows[k])]
        k+=1
        if k==n: break
    return k

def test(points,weights,anchors,B,p=None):
    D=len(points);q=D-2
    assert len(set(anchors))==3
    r=lambda x:x % p if p else x
    iv=lambda x:pow(x,-1,p) if p else F(1,x)
    v=lambda indices:[0 if i==0 else 2 if i==D-1 else 1 for i in indices]
    L=[[[1]+[r(x-y) for x,y in zip(u,points[anchors[(m+1)%3]])]
        +[iv(weights[s]) if s==anchors[m] else 0] for s,u in enumerate(points)]
       for m in range(3)]
    H=[[[(r(x) if v((j,))[0]==max(v((k,))[0] for k,h in enumerate(row) if h) else 0)
          for j,x in enumerate(row)] for row in leg] for leg in L]
    for leg in L+H:
        assert rank(leg,p)==D
    weights_checked={i:0 for i in range(7)}
    errors=0
    for I in product(range(D),repeat=3):
        degree=sum(v(I))
        coeff=r(sum(weights[s]*L[0][s][I[0]]*L[1][s][I[1]]*L[2][s][I[2]] for s in range(D)))
        if degree==2:
            J=[i for i in I if i]
            target=1 if len(J)==1 else B[J[0]-1][J[1]-1]
            assert coeff==r(target)
        elif degree==3:
            assert coeff==r(sum(weights[s]*H[0][s][I[0]]*H[1][s][I[1]]*H[2][s][I[2]] for s in range(D)))
            errors+=int(coeff!=0)
        else:
            assert coeff==0
        weights_checked[degree]+=1
    assert errors>0
    return dict(q=q,field=p or 'Q',anchors=anchors,coefficients=D**3,degree_hist=weights_checked,degree3_support=errors,independent_factor_matrices=6)

def canon(q):
    eta=F(3,4*q)
    pts=[[F(0)]*q]+[[F(i==j) for j in range(q)] for i in range(q)]+[[eta]*q]
    pts=[[u+sum(a)/q for u in a] for a in pts] # R^(-1)=I+11^T/q
    lam=[-F(1,4)]+[-eta]*q+[F(1)]
    return pts,[-l/eta for l in lam],[[int(i==j) for j in range(q)] for i in range(q)]

rows=[]
for q in range(1,13):
    pts,lam,B=canon(q)
    for anchors in permutations((0,1,q+1)):
        rows.append(test(pts,lam,anchors,B))
    def mf(x,p):
        x=F(x)
        return x.numerator*pow(x.denominator,-1,p)%p
    for p in (5,7,11,13,17,19,23,29,31):
        if q%p==0: continue
        rows.append(test([[mf(x,p) for x in a] for a in pts],[mf(x,p) for x in lam],(0,1,q+1),B,p))
# Exact characteristic 2 on genuine noncanonical alternating form, even q.
for q in (2,4,6,8,10):
    pts=[[0]*q]+[[int(i==j) for j in range(q)] for i in range(q)]+[[1]*q]
    rows.append(test(pts,[1]*(q+2),(0,1,q+1),[[int(i!=j) for j in range(q)] for i in range(q)],2))
ans=dict(status='PASS',cases=len(rows),exact_coefficients=sum(x['coefficients'] for x in rows),nonsingular_factor_matrices=sum(x['independent_factor_matrices'] for x in rows),replay=rows)
Path(__file__).with_name('result.json').write_text(json.dumps(ans,indent=2)+'\n')
print(json.dumps({k:v for k,v in ans.items() if k!='replay'}))
