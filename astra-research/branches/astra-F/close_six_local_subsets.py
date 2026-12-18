#!/usr/bin/env python3
"""Exact rational binary-quadratic obstructions for the last small local subsets."""
from finish_local_subset_surgery import rankq
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from pathlib import Path
import json


def null_basis_q(A,n=16):
    p={}
    for v in A:
        x={i:F(a) for i,a in enumerate(v) if a}
        while x:
            h=max(x);g=x[h]
            if h not in p:p[h]={i:a/g for i,a in x.items()};break
            for i,a in p[h].items():
                b=x.get(i,0)-g*a
                if b:x[i]=b
                else:x.pop(i,None)
    Q=[]
    for i in range(n):
        if i in p:continue
        x=[F(0)]*n;x[i]=F(1)
        for h,row in sorted(p.items()):x[h]=-sum(a*x[j] for j,a in row.items() if j!=h)
        Q.append(x)
    assert all(not sum(a*b for a,b in zip(u,v)) for u in A for v in Q)
    return Q


def mul1(P,x):return [sum(a*b for a,b in zip(v,x)) for v in P]

def roots(p):
    c,b,a=p;out=set()
    if c==0:out.add((F(1),F(0))) # second homogeneous coordinate 0
    if c:
        D=b*b-4*c*a
        if D>=0:
            rn=isqrt(D.numerator);rd=isqrt(D.denominator)
            if rn*rn==D.numerator and rd*rd==D.denominator:
                R=F(rn,rd)
                out.add(((-b+R)/(2*c),F(1)));out.add(((-b-R)/(2*c),F(1)))
    elif b:out.add((-a/b,F(1)))
    return out


def check(S,T):
    axes=[rankq([T[t][m] for t in S]) for m in range(3)]
    k=next(m for m in range(3) if axes[m][0]==len(S)-1);d,=axes[k][1]
    V=[T[t][(k+1)%3] for t in S];W=[T[t][(k+2)%3] for t in S]
    A=[i for i in range(len(S)) if d[i]];Z=[i for i in range(len(S)) if not d[i]]
    assert len(A)==3
    i,j,l=A
    C0=[F(1),F(0),F(-d[i],d[l])];C1=[F(0),F(1),F(-d[j],d[l])]
    survives=None;steps=[]
    for t in range(1<<len(Z)):
        P=null_basis_q([V[z] for i,z in enumerate(Z) if t>>i&1]);Q=null_basis_q([W[z] for i,z in enumerate(Z) if not (t>>i&1)])
        Vq=[mul1(P,V[i]) for i in A];Wq=[mul1(Q,W[i]) for i in A]
        X=[[sum(a*u[x]*v[y] for a,u,v in zip(C0,Vq,Wq)) for y in range(len(Q))] for x in range(len(P))]
        Y=[[sum(a*u[x]*v[y] for a,u,v in zip(C1,Vq,Wq)) for y in range(len(Q))] for x in range(len(P))]
        for p,q in combinations(range(len(P)),2):
            for i,j in combinations(range(len(Q)),2):
                zz=(X[p][i]*X[q][j]-X[p][j]*X[q][i],
                    X[p][i]*Y[q][j]+Y[p][i]*X[q][j]-X[p][j]*Y[q][i]-Y[p][j]*X[q][i],
                    Y[p][i]*Y[q][j]-Y[p][j]*Y[q][i])
                if not any(zz):continue
                if survives is None or any(zz[0]*x*x+zz[1]*x*y+zz[2]*y*y for x,y in survives):
                    survives=roots(zz) if survives is None else {(x,y) for x,y in survives if not (zz[0]*x*x+zz[1]*x*y+zz[2]*y*y)}
                    steps.append({'partition':t,'row_pair':(p,q),'column_pair':(i,j),'polynomial':list(map(str,zz))})
    return {'terms':S,'axis':k,'active':A,'factor_relation':d,'certificate':steps,
            'possible_projective_active_lines':None if survives is None else [list(map(str,r)) for r in sorted(survives)],
            'obstructed':survives is not None and len(survives)<=1}


def main():
    T=json.loads(Path('at50_integer_factors.json').read_text())['terms']
    import sys
    src=sys.argv[1] if len(sys.argv)>1 else 'at50_local_subset_finish.json'
    data=json.loads(Path(src).read_text());S=[r['ids'] for r in data.get('records',data.get('results',[])) if r['verdict']=='unresolved']
    O=[check(a,T) for a in S]
    print(*[(u['terms'],u['possible_projective_active_lines']) for u in O],sep='\n')
    Path(sys.argv[2] if len(sys.argv)>2 else 'at50_local_subset_last_six.json').write_text(json.dumps({'records':O},indent=2)+'\n')
if __name__=='__main__':main()
