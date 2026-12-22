#!/usr/bin/env python3
from itertools import combinations
from math import comb
import argparse
P=101
def model(n,ks):
    t=[]; B=2*n; C=2*n
    for w in range(n):
        for i in range(2):
            for j in range(2):
                t.append((2*i+j,2*w+i,2*w+j))
    for k in ks:
        for i in range(k):
            t.extend([(0,B+i,C+i),(1,B+i,C+i+1)])
        B+=k; C+=k+1
    return (4,B,C),t

def rank_koz(L,T,mode,p):
    xyz=[mode]+[j for j in range(3) if j!=mode]
    A,B,C=(L[i] for i in xyz)
    t=[[] for _ in range(B)]
    for s in T:
        i,j,l=(s[q] for q in xyz)
        t[j].append((i,l))
    lists=list(combinations(range(A),p))
    dest={s:l for l,s in enumerate(combinations(range(A),p+1))}
    table={}
    inv=[0]+[pow(i,-1,P) for i in range(1,P)]
    for c in lists:
        for j in range(B):
            a={}
            for i,l in t[j]:
                if i not in c:
                    row=C*dest[tuple(sorted(c+(i,)))]+l
                    a[row]=1 if sum(v<i for v in c)%2==0 else P-1
            while a:
                n=min(a); z=a[n]
                if n not in table:
                    f=inv[z]; table[n]={i:x*f%P for i,x in a.items()}
                    break
                for i,x in table[n].items():
                    y=(a.get(i,0)-z*x)%P
                    if y: a[i]=y
                    else: a.pop(i,None)
    r=len(table); d=comb(A-1,p)
    return r, d, (r+d-1)//d, len(lists)*B-r

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--pmax',type=int,default=3)
    parser.add_argument('--p',type=int,default=101)
    args=parser.parse_args(); P=args.p
    for n in (1,2,3):
        for ks in [(k,) for k in range(1,13)]+[(k,k) for k in range(1,8)]:
            L,T=model(n,ks)
            print(n,ks,L,[(m,s,rank_koz(L,T,m,s)) for m in (1,2) for s in range(min(args.pmax,L[m]-1)+1)],flush=True)
