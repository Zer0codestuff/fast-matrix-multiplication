#!/usr/bin/env python3
"""Exhaust physical-label monomial shifts for a scalar chart; exact difference constraints."""
from scalar_strips import *
def costs(a,t,X):
    k=(a-1)%3
    P=[{j:labelmin(z[a],a,a,{j},t) for j in X}for z in S0]
    Q=[{j:labelmin(z[k],a,k,{j},t) for j in X}for z in S0]
    E={}
    for i,j in itertools.product(X,repeat=2):
        seq=[(p[i]+q[j],h)for h,(p,q)in enumerate(zip(P,Q,strict=True))if max(p[i],q[j])<INF]
        if seq:E[i,j]=min(seq)
    return P,Q,E
def solve(a,t,X):
    P,Q,E=costs(a,t,X);V=dict.fromkeys(X,0);prev={}
    for _ in X:
        n=0
        for (i,j),(c,h)in E.items():
            if V[j]>V[i]+c:V[j]=V[i]+c;prev[j]=(i,h,c);n+=1
        if n==0:
            live=sum(min(p[i]+V[i] for i in X)+min(q[j]-V[j]for j in X)==0 for p,q in zip(P,Q,strict=True))
            return dict(feasible=True,powers=V,live=live)
    # Negative cycle; an explicit telescoping certificate.
    j=next(j for (i,j),(c,h) in E.items() if V[j]>V[i]+c)
    for _ in X:j=prev[j][0]
    z=j;L=[]
    while not L or z!=j:
        i,h,c=prev[z];L.append((i,z,h,c));z=i
    assert sum(c for i,j,h,c in L)<0
    return dict(feasible=False,cycle=L)
def main():
    R={}
    for a,t in itertools.product(range(3),(0,1,-1)):
        j=f'{a},{t}';R[j]={}
        for mask in range(1,16):
            X=sorted(i for i in range(4)if mask>>i&1)
            R[j][mask]=solve(a,t,X)
        print(j,[(mask,z.get('powers'),z.get('live'))for mask,z in R[j].items()if z['feasible']],
              'full',R[j][15],flush=True)
    (H/'scalar-shifts.json').write_text(json.dumps(R,indent=2)+'\n')
if __name__=='__main__':main()
