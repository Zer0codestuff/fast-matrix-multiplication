#!/usr/bin/env python3
"""Compare raw simultaneous annihilator equations with holonomy predictions."""
from itertools import product
from pathlib import Path
import json
from verify import matmul,rank,kernel,commutant

H=Path(__file__).resolve().parent

def eye(s):return [[int(i==j) for j in range(s)] for i in range(s)]
def neg(A):return [[-x for x in u] for u in A]
def tr(A):return list(zip(*A))
def diag(D):
    n=len(D[0])
    return [[D[i][h][k] if i==j else 0 for j,k in product(range(len(D)),range(n))] 
            for i,h in product(range(len(D)),range(n))]

def complements(old,cand):
    T=[u[:] for u in old];m=len(T);L=[]
    for U in cand:
        if rank(T+[U])>m:
            T.append(U);L.append(U);m+=1
    return L

def raw_dims(m,n,labels):
    A=[];B=[];D=[]
    s=len(labels[0][2])
    for i,j,U in labels:
        A.extend(([int(k==i) for k in range(m)],)*2)
        B.extend(([int(k==j) for k in range(n)],)*2)
        D.extend((U,neg(U)))
    slots=len(A);N=slots*s
    X=[[A[j][i]*int(u==v) for j,v in product(range(slots),range(s))] for i,u in product(range(m),range(s))]
    Y=[[B[j][i]*int(u==v) for j,v in product(range(slots),range(s))] for i,u in product(range(n),range(s))]
    D=diag(D)
    left0=matmul(X,D);right0=matmul(Y,tr(D))
    assert not any(v for u in matmul(left0,tr(Y)) for v in u)
    R0=kernel(left0);L0=kernel(right0)
    L1=complements(X,L0);R1=complements(Y,R0)
    assert len(L1)==len(R1)==s*(slots-m-n)
    Kv=[];Jv=[]
    for e,i,j in product(range(slots),range(s),range(s)):
        Kv.append([u[e*s+i]*v[e*s+j] for u,v in product(X,R0)]+
                   [u[e*s+i]*v[e*s+j] for u,v in product(L0,Y)])
        Jv.append([u[e*s+i]*v[e*s+j] for u,v in product(L1,R1)])
    k=rank(tr(Kv));j=rank(tr(Kv)+tr(Jv))
    return dict(raw_compatible_dimension=slots*s*s-k,raw_visible_output_dimension=j-k,refund_width=len(L1),source_slots=slots)

def qembed(G):
    n=len(G[0]);k=len(G)+1;m=n*k
    P=[[(i//n+1)*int(i==j) for j in range(m)] for i in range(m)]
    Q=[]
    for i in range(m):
        a,b=divmod(i,n);V=[]
        for j in range(m):
            c,d=divmod(j,n)
            V.append(G[a][b][d] if a==c and a<len(G) else int(c==a+1 and b==d))
        Q.append(V)
    return P,Q

def in_matroid_component(P):
    from verify import rref
    r=len(P);m=len(P[0])
    # Choose the canonical row-basis pivot sets, then enumerate other bases
    # only in tiny fixtures by full rank and compare their edge components.
    from itertools import combinations
    out=[]
    for I in combinations(range(m),r):
        B=[[row[j] for j in I] for row in P]
        if rank(B)!=r:continue
        L=[b+u for b,u in zip(B,P)];N,_=rref(L)
        E=[{k} for k in range(m)]
        for q,j in enumerate(I):
            for i,v in enumerate(N[q][r:]):
                if v and i!=j:
                    a=next(x for x in E if i in x);b=next(x for x in E if j in x)
                    if a!=b:E=[x for x in E if x is not a and x is not b]+[a|b]
        out.append(sorted(sorted(c) for c in E))
    assert out and all(o==out[0] for o in out)
    return dict(all_bases=len(out),components=out[0])

def main():
    I=eye(2);P=[[1,1],[0,1]];Q=[[1,0],[1,1]];K=[[0,1],[1,1]]
    T=[(0,0,I),(0,1,P),(1,0,Q)]
    U=T+[(1,1,matmul(matmul(Q,K),P))]
    V=T+[(2,0,K),(1,1,matmul(matmul(Q,P),P)),(2,1,matmul(matmul(K,Q),P))]
    cases=[
      ('tree',2,2,T,4,4),
      ('one_cycle',2,2,U,2,2),
      ('two_noncommuting_cycles',3,2,V,1,1),
      ('one_cycle_and_invisible_component',3,3,U+[(2,2,P)],6,2),
    ]
    rows=[]
    for name,m,n,L,a,b in cases:
        out=raw_dims(m,n,L);assert out['raw_compatible_dimension']==a and out['raw_visible_output_dimension']==b
        rows.append(dict(name=name,**out))
    generators=[P,Q,K,[[1,2],[0,1]]]
    embedding=commutant(qembed(generators));assert embedding==commutant(generators)==1
    bases=[]
    for U0 in ([[1,0,1,0,0,0],[0,1,1,0,0,0],[0,0,0,1,1,0]],
               [[1,0,1,0,2,1],[0,1,1,0,3,-1]],[[1,0,1,1],[0,1,0,1]]):
        bases.append(in_matroid_component(U0))
    O=dict(four_primary_graph_replays=rows,commutant_two_operator_embedding=embedding,matroid_basis_independence=bases)
    (H/'graph-independent-audit.json').write_text(json.dumps(O,separators=(',',':'))+'\n')
    print(O,flush=True)
if __name__=='__main__':main()
