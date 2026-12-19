#!/usr/bin/env python3
"""Check triangular stabilizer elimination on native exact coefficient triples."""
from itertools import product,combinations
import json
from transvection_test import F
def rk(F,A):
    D={}
    for x in A:
        z=list(x)
        for i in range(len(z)):
            c=z[i]
            if not c:continue
            if i in D:z=[F.s(u,F.N[F.m(c,w)]) for u,w in zip(z,D[i])]
            else:
                d=F.inv(c);D[i]=[F.m(v,d) for v in z];break
    return len(D)
def dot(F,a,b):return F.s(*(F.m(x,y) for x,y in zip(a,b)))
def mm(F,A,B):
    return [[dot(F,a,b) for b in zip(*B)] for a in A]
def ident(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def sub(F,A,B):return [[F.s(x,F.N[y]) for x,y in zip(u,v)] for u,v in zip(A,B)]
def arrow(F,h,w,r,style):
    if style==0:return ident(h)
    a=[(i+2)%F.q for i in range(h-1)]
    b=[(2*i+1)%F.q for i in range(w-1)]
    return [[F.s(int(i==j and i<r-1),F.m(a[i],b[j])) for j in range(w-1)]+[a[i]] for i in range(h-1)]+[b+[1]]
def stabilizer(F,D,Ar):
    # Arrow j->j+1, with all H identity. Make a linear system in shears.
    cols=[];key=[(i,j) for i in range(3) for j in range(D[i]-1)]
    for v,w in key:
        G=[[[int(i==w and j==d-1 and s==v) for j in range(d)] for i in range(d)] for s,d in enumerate(D)]
        col=[]
        for i,A in enumerate(Ar):
            B=sub(F,mm(F,G[(i+1)%3],A),mm(F,A,G[i]))
            col+=sum(B,[])
        cols.append(col)
    return len(key)-rk(F,zip(*cols))
def rows_check(F,A,r):
    b=A[-1][:-1];X=[a[:-1] for a in A[:-1]];w=len(b)
    if any(b):
        j=next(j for j,x in enumerate(b) if x)
        U=[]
        for i in range(w):
            if i==j:continue
            a=[int(k==i) for k in range(w)];a[j]=F.N[F.m(b[i],F.inv(b[j]))];U.append(a)
    else:U=ident(w)
    Y=mm(F,X,list(zip(*U)));t=max(0,r-3)
    if t:
        I=next(I for I in combinations(range(len(X)),t) if rk(F,[Y[i] for i in I])==t)
    else:I=()
    params=list(combinations(I,2));fixed=0
    for s in product(range(F.q),repeat=len(params)):
        H=ident(len(Y))
        for (i,j),a in zip(params,s):H[i][j]=a
        if mm(F,H,Y)==Y:fixed+=1
    assert fixed==1
    return dict(selected_rows=len(I),prefix_groups=F.q**len(params),prefix_elements_fixing_test=1)
def example(F,D,R,style):
    Ar=[arrow(F,D[(j+1)%3],D[j],R[j],style) for j in range(3)]
    assert [rk(F,x) for x in Ar]==list(R)
    r=min(R);k=stabilizer(F,D,Ar);assert k<=r
    p=rows_check(F,Ar[0],r)
    return dict(q=F.q,dimensions=D,arrow_ranks=R,shear_stabilizer_dimension=k,**p)
if __name__=='__main__':
    F3=F(3);F4=F(2,(1,1,1))
    print(json.dumps([example(F3,(6,6,6),(6,6,6),0),example(F3,(4,5,6),(4,5,4),1),
                      example(F4,(2,3,4),(2,3,2),1)],indent=2))
