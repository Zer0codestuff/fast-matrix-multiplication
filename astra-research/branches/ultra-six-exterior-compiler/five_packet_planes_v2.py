#!/usr/bin/env python3
"""Replay the exact rank-(2,3) packet incidence atlas on new exterior seeds."""
from five_to_ten import *
from atlas import primitive
from residual_packets import normalize_space

if __name__=='__main__':
    items=[];seen=set()
    for f in sorted(D.glob('5x5x5_r93*.fmm.gz')):
        d,T=e.load(f);e.verify(d,T);R=normalize(T)
        if frozenset(R) not in seen:seen.add(frozenset(R));items.append((f,R))
    Z=[]
    for i,(f,T)in enumerate(items):
        Z.append(f'{i} {len(T)}\n')
        Z.extend(' '.join(map(str,primitive(A)))+'\n'for _,V in T for A in V)
    import subprocess
    out=subprocess.run([B/'ultra-six-ten-rectangles/broad_v2.run'],input=''.join(Z),capture_output=True,check=True,text=True).stdout
    Q0=[[]for _ in items];j=None
    for line in out.splitlines():
        p=line.split()
        if p[0]=='SOURCE':
            j=int(p[1]);continue
        h,s,n,*I=map(int,p);assert len(I)==n
        k=(h+1)%3;f,T=items[j]
        for J in combinations(I,5):
            U=[dict(T[i][1][h])for i in J];V=[dict(T[i][1][k])for i in J]
            A,p=normalize_space([[a.get(i,Q(0))for i in range(25)]for a in U])
            C,q=normalize_space([[a.get(i,Q(0))for i in range(25)]for a in V])
            if sorted((len(p),len(q)))!=[2,3]:continue
            M=[[a.get(i,Q(0))*b.get(j,Q(0))for i,j in product(p,q)]for a,b in zip(U,V)]
            X,z=normalize_space(M);assert len(z)==5
            w=next(i for i in range(6)if i not in z);Y=[Q(0)]*6;Y[w]=1
            for i,V0 in zip(z,X):Y[i]=-V0[w]
            rho=rank([dict(enumerate(Y[i:i+len(q)]))for i in range(0,6,len(q))])
            Q0[j].append(dict(h=h,I=J,normal_rank=rho,normal=list(map(str,Y))))
    for (f,T),S in zip(items,Q0):
        print(json.dumps(dict(seed=f.name,hits=S)),flush=True)
