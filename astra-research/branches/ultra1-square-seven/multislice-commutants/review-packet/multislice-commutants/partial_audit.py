#!/usr/bin/env python3
"""Exact raw compatible-output ranks for matched partial and full taped refunds."""
from itertools import product
from pathlib import Path
import json
from verify import matmul,rank

H=Path(__file__).resolve().parent

def diag(T):
    s=len(T[0]);r=len(T)
    return [[T[i][u][v] if i==j else 0 for j,v in product(range(r),range(s))]
            for i,u in product(range(r),range(s))]

def pull(p,d):
    f=json.loads(p.read_text());M=f['M'];s=f['s'];w=f['refund'];n=6*s
    A=f['A'];B=f['B'];X=[[A[i][j]*int(u==v) for i,v in product(range(6),range(s))] for j,u in product(range(2),range(s))]
    Y=[[B[i][j]*int(u==v) for i,v in product(range(6),range(s))] for j,u in product(range(2),range(s))]
    L=[[0]*n for _ in range(w)];R=[[0]*n for _ in range(w)]
    D0=[[[0]*s for _ in range(s)] for _ in range(6)]
    for k,i,j in product(range(6),range(s),range(s)):
        a,b,c=f['gates'][k*s*s+i*s+j]
        if j==0:
            for t,e,z in a:
                if e==1:L[t-2*s][k*s+i]=z
        if i==0:
            for t,e,z in b:
                if e==1:R[t-2*s][k*s+j]=z
        for t,e,z in c:
            if e==-2:
                assert t==s*s
                D0[k][i][j]=z
    D=diag(D0)
    assert not any(v for u in matmul(matmul(X,D),list(zip(*(Y+R)))) for v in u)
    assert not any(v for u in matmul(matmul(X+L,D),list(zip(*Y))) for v in u)
    assert matmul(matmul(L,D),list(zip(*R)))==[[int(i==j) for j in range(w)] for i in range(w)]
    C=[];E=[]
    for k,i,j in product(range(6),range(s),range(s)):
        u,v=k*s+i,k*s+j
        C.append([a[u]*b[v] for a,b in product(X,Y+R)]+[a[u]*b[v] for a,b in product(L,Y)])
        E.append([a[u]*b[v] for a,b in product(L,R)])
    eq=list(zip(*C))
    a=rank(eq)
    vis=rank(eq+list(zip(*E)))-a
    delta=2*s-w
    upper=max(s*s/d,2*s*delta)+12*s*delta
    assert vis<=upper
    if delta==0:assert vis==s*s//d
    return dict(M=M,period=d,block=s,paired_width=w,raw_compatible=6*s*s-a,visible_output=vis)

def main():
    F=H.parent/'block-selectors'
    cases=[pull(F/f'zero-refund-M{M}-s{s}.json',d) for M,s,d in ((17,4,4),(17,5,4),(27,8,9),(33,5,5),(33,6,5))]
    (H/'partial-independent-audit.json').write_text(json.dumps(cases,separators=(',',':'))+'\n')
    print(cases,flush=True)
if __name__=='__main__':main()
