#!/usr/bin/env python3
"""Necessary finite classification of abstractions avoiding generic four-dyad substitution."""
from residual_release4_five_outer_substitution import prepare,D
from itertools import product,combinations
from collections import Counter
import json,sys

def span(B):
    K={0}
    for b in B:K|={x^b for x in K}
    return tuple(sorted(K))
def spaces(d):
    return sorted({span(B) for n in range(d+1) for B in combinations(range(1,1<<d),n)},key=lambda q:(len(q),q))
def tensor(a,b,c):
    return sum(((a>>i&1)&(b>>j&1)&(c>>k&1))<<(6*i+2*j+k) for i,j,k in product(range(3),range(3),range(2)))
def T2(words):
    x=0
    for v in words:x^=v
    return x
def main(n='4x4x4_48_201'):
    _,I,_,_,_,G=prepare(n);A=sum(G,[])
    E=[tuple(v>>8 for v in z) for z in A]
    Q=T2(tensor(*x) for x in E)
    S3=spaces(3);S2=spaces(2);Z=[]
    assert len(S3)==16 and len(S2)==5
    R=Counter()
    for U,V in product(S3,repeat=2):
        a,b=len(U).bit_length()-1,len(V).bit_length()-1
        Y=span([tensor(x,y,z) for x,y,z in product(U,V,(1,2))])
        # Coset representative in quotient mod U⊗V⊗F2²: exact echelon reduction.
        G0={}
        for y in Y:
            while y:
                k=y.bit_length()-1
                if k not in G0:G0[k]=y;break
                y^=G0[k]
        def mod(v):
            for j,w in sorted(G0.items(),reverse=True):
                if v>>j&1:v^=w
            return v
        R0=mod(Q);D0={mod(tensor(x,y,z)) for x,y,z in product(range(1,8),range(1,8),range(1,4))}
        if not R0:t=0
        elif R0 in D0:t=1
        elif any(R0^r in D0 for r in D0):t=2
        else:
            two={x^y for x,y in product(D0,repeat=2)}
            t=3 if any(R0^r in two for r in D0) else 4
        for W in S2:
            c=len(W).bit_length()-1;k=7-a-b-c
            e=sum(x not in U or y not in V or z not in W for x,y,z in E)
            m=k-e
            if m<t:continue
            R[a,b,c,m,t]+=1
            Z.append({'A':U,'B':V,'C_olds':W,'max_exc':m,'min_exc':t,'old_exc':e})
    print('surviving generic deficiency policies',len(Z),'profiles',sorted(R.items()),flush=True)
    for i,q in enumerate(Z):print(i,q)
    (D/(n+'_release4_outer_matroid_deficiency.json')).write_text(json.dumps({'released':I,'old_outer':E,'policies':Z},separators=(',',':'))+'\n')
if __name__=='__main__':main(*(sys.argv[1:] or []))
