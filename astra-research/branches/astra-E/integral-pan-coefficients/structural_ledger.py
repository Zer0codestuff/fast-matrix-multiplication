#!/usr/bin/env python3
"""Check all 64 coefficients of the 15-add Winograd kernel and the guarded tail ledger."""
from collections import Counter
from itertools import product
import json

def ver_winograd():
    left=[{x:1} for x in range(4)]
    right=[{x:1} for x in range(4)]
    counts=Counter()
    def lin(tag,A,B,s=1):
        counts[tag]+=1
        Z=A.copy()
        for u,v in B.items():
            w=Z.get(u,0)+s*v
            if w:Z[u]=w
            else: Z.pop(u,None)
        return Z
    def prod(A,B):return {(u,v):a*b for u,a in A.items()for v,b in B.items()}
    a,b,c,d=left;e,f,g,h=right
    s1=lin('A',c,d);s2=lin('A',s1,a,-1);s3=lin('A',a,c,-1);s4=lin('A',b,s2,-1)
    t1=lin('B',f,e,-1);t2=lin('B',h,t1,-1);t3=lin('B',h,f,-1);t4=lin('B',t2,g,-1)
    p1,p2,p3,p4,p5,p6,p7=[prod(u,v)for u,v in zip((a,b,s4,d,s1,s2,s3),(e,g,h,t4,t1,t2,t3),strict=True)]
    u1=lin('O',p1,p2);u2=lin('O',p1,p6);u3=lin('O',u2,p7);u4=lin('O',u2,p5)
    y=[u1,lin('O',u4,p3),lin('O',u3,p4,-1),lin('O',u3,p5)]
    assert counts=={'A':4,'B':4,'O':7}
    for i,j,u,v in product(range(2),range(2),range(4),range(4)):
        assert y[2*i+j].get((u,v),0)==(u//2==i and v%2==j and u%2==v//2)
    return dict(additions=dict(counts),products=7,coefficients=64,errors=0)
def row(q,g):
    h=q+g;L=set(range(q));H=set(range(q,h))
    S=list(range(h));T=S.copy()
    for i in range(g):S[i],S[q+i]=S[q+i],S[i]
    for j in range(min(g,q-g)):T[g+j],T[q+j]=T[q+j],T[g+j]
    X=set();Y=set();small=[];large=[];outzeros=[]
    for i,j,k in product(range(h),repeat=3):
        live=not((i in H or k in H) and T[j]==i and S[i]==k)
        if j in H and (i in H or k in H):
            assert (i in H and j in H) or (j in H and k in H)
            if live:small.append((i,j,k))
            else:outzeros.append((i,j,k))
        elif live:
            X.add((i,k));Y.add((j,i));large.append((i,j,k))
    z=max(0,2*g-q)
    assert len(outzeros)==z and len(small)==g*g*(h+q)-z
    M=sum((i in L or k in L)for i,j,k in small)
    assert M==2*g*g*q-z
    for i,j,k in small:
        if (i,k) in X:M+=1
        if (j,i) in Y:M+=1
        X.add((i,k));Y.add((j,i))
    assert len(X)==len(Y)==h*h
    assert M==2*g*g*q-z+2*(g*g*(h+q)-z)-g*g
    D=g*g*(h+q)//8
    hybrid=15*D+4*D
    delta_prod=len(small)-7*D
    assert delta_prod>0 and M>hybrid
    return dict(q=q,g=g,live_face=len(small),pruned_zero_cells=z,winograd_tiles=D,
                delta_products=delta_prod,additions_removable=M,additions_added_upper=hybrid,
                delta_additions_lower=M-hybrid)
if __name__=='__main__':
    print(json.dumps(dict(winograd=ver_winograd(),cases=[row(q,g)for q in range(4,26,2)
                      for g in range(2,q+1,2)]),indent=2))
