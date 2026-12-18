"""Recover the moving six-term punctured block over the exact rational parameter."""
from itertools import product,combinations,permutations
from pathlib import Path
from collections import Counter
import json
import sympy as sp
from sympy.polys.fields import field
K,u=field('u',sp.QQ);zero=K.zero;one=K.one
x,l=sp.symbols('u λ')

def ff(a):return K.from_expr(sp.sympify(a))
def dot(A,B):return sum((a*b for a,b in zip(A,B) if a and b),zero)
def mul(A,B):return [[dot(a,b) for b in zip(*B)] for a in A]
def inv(A):
    r=len(A);assert all(len(a)==r for a in A)
    L=[list(a)+[one if i==j else zero for j in range(r)] for i,a in enumerate(A)]
    for j in range(r):
        q=next(k for k in range(j,r) if L[k][j]);L[q],L[j]=L[j],L[q]
        d=L[j][j];L[j]=[a/d for a in L[j]]
        for k in range(r):
            if k!=j and L[k][j]:
                z=L[k][j];L[k]=[a-z*b for a,b in zip(L[k],L[j])]
    return [z[r:] for z in L]
def basis(A):
    R={};J=[]
    for i,f in enumerate(A):
        v=list(f)
        for j,r in R.items():
            w=v[j]
            if w:v=[a-w*b for a,b in zip(v,r)]
        if not any(v):continue
        j=next(k for k,a in enumerate(v) if a);w=v[j]
        R[j]=[a/w for a in v];J.append(i)
    return R,J
def null(A,n=None):
    if n is None:n=len(A[0])
    R,J=basis(A)
    out=[]
    for i in range(n):
        if i in R:continue
        v=[one if i==j else zero for j in range(n)]
        for j,r in sorted(R.items(),reverse=True):
            v[j]=-dot(v[j+1:],r[j+1:])
        assert all(not dot(w,v) for w in A)
        out.append(v)
    return out

def ev0(z):
    if not z:return zero
    d=z.denom.evaluate(0,0);a=z.numer.evaluate(0,0)
    return K(a/d) if d else None

def compact(T):
    U=[]
    for j in range(3):
        q,p=(j+1)%3,(j+2)%3
        def col(a,b):return [T[tuple(r[j0] for j0 in ((3-j)%3,(4-j)%3,(5-j)%3))] for r in [(x,a,b) for x in range(8)]]
        # coordinate tuple constructed directly to avoid orientation confusion
        L=[]
        for a,b in product(range(8),repeat=2):
            c=[0]*3;c[q]=a;c[p]=b
            v=[]
            for i in range(8):
                c[j]=i;v.append(T[tuple(c)])
            L.append(v)
        Z=[[ev0(w) for w in v] for v in L]
        assert all(all(w is not None for w in v) for v in Z)
        _,I=basis(Z)
        _,J=basis(list(map(list,zip(*(Z[i] for i in I)))))
        assert len(I)==len(J)==4
        S=list(map(list,zip(*(L[i] for i in I))))
        E=mul(S,inv([S[i] for i in J]))
        L0=mul(E,[[z[i] for z in L] for i in J])
        assert L0==list(map(list,zip(*L))),('moving marginal dimension >4',j)
        U.append((J,E));print('mode compact rank',j,len(J),flush=True)
    V={(a,b,c):T[U[0][0][a],U[1][0][b],U[2][0][c]] for a,b,c in product(range(4),repeat=3)}
    return V,U

def transforms(T,A,n):
    S=T
    for j,M in enumerate(A):
        W={}
        for q in product(range(n),repeat=3):
            row=[]
            for a in range(n):
                b=list(q);b[j]=a;row.append(S[tuple(b)])
            W[q]=dot(M[q[j]],row)
        S=W
    return S

def locate(T):
    J=[]
    for v in product(range(4),repeat=3):
        L=[]
        for k in range(3):
            for i,j in product(range(4),repeat=2):
                q=list(v);q[k]=j;L.append(T[tuple(q)] if v[k]==i else zero)
        J.append(L)
    N=null(J);print('stabilizer dimension',len(N),flush=True)
    assert len(N)==5
    def mats(v):return [[list(v[16*j+4*k:16*j+4*k+4]) for k in range(4)] for j in range(3)]
    def chart(E):
        C=[]
        for A in E:
            # Faddeev-LeVerrier avoids uncontrolled expression simplification.
            I=[[one if i==j else zero for j in range(4)] for i in range(4)]
            M=[v.copy() for v in I];poly=[one]
            for k in range(1,5):
                M=mul(A,M);q=-sum((M[j][j] for j in range(4)),zero)/k
                poly.append(q);M=[[a+q*I[i][j] for j,a in enumerate(r)] for i,r in enumerate(M)]
            v=sum(a.as_expr()*l**(4-j) for j,a in enumerate(poly))
            g=sp.Poly(v,l,domain=sp.QQ.frac_field(x))
            Z=g.ground_roots()
            if len(Z)!=4:return None
            T0=[]
            for a in sorted(Z,key=lambda v:str(v)):
                z=ff(a);B=[[v-z*I[i][j] for j,v in enumerate(r)] for i,r in enumerate(A)]
                M=null(B)
                assert len(M)==1
                T0.append(M[0])
            C.append(list(map(list,zip(*T0))))
        return C
    # Free parameters in the stabilizer are chart-dependent; try rational
    # combinations chosen to separate all four eigencharacters.
    for h in [(1,2,3,5,7), (0,1,2,3,4), (0,0,1,2,3), (0,1,1,2,3), (3,1,4,1,5), (1,3,9,27,81)]:
        v=[sum((a*r[i] for a,r in zip(h,N) if a and r[i]),zero) for i in range(48)]
        W=chart(mats(v))
        if W:
            S=transforms(T,[inv(E) for E in W],4)
            return W,S
    raise RuntimeError('No split generic torus chart')

def align(S):
    U=[(k,v) for k,v in S.items() if v];assert len(U)==7
    tar={(2*a+b,2*b+c,2*c+a) for a,b,c in product(range(2),repeat=3) if (a,b,c)!=(0,0,0)}
    P=list(permutations(range(4)))
    al=[A for A in product(P,repeat=3) if {tuple(A[j][v[j]] for j in range(3)) for v,w in U}==tar]
    assert len(al)==1
    Q,_=zip(*U);D=sp.Matrix([[int(q[k]==i) for k in range(3) for i in range(4)] for q in Q]);assert D.rank()==7
    I=None
    for v in combinations(range(12),7):
        U0=D[:,list(v)];h=U0.det()
        if abs(h)==1:
            I=U0.inv();break
    assert I is not None
    scale=[one]*12
    for j,q in zip(v,range(7)):
        w=one
        for k in range(7):
            if I[q,k]:w*=U[k][1]**int(I[q,k])
        scale[j]=w
    assert all(scale[i]*scale[4+j]*scale[8+k]==w for (i,j,k),w in U)
    return al[0],scale,U

def run():
    data=json.load(open('audit_F_DPS201_reparam_exact_result.json'))
    T={v:ff(q) for v,q in zip(product(range(8),repeat=3),data['target_local_tensor'])}
    H,E=compact(T)
    A,S=locate(H)
    perm,scale,W=align(S)
    G=[]
    for k in range(3):
        Si=[[scale[4*k+j] if perm[k][j]==i else zero for i in range(4)] for j in range(4)]
        G.append(mul(mul(E[k][1],A[k]),Si))
    obj=dict(local_permutations=perm,seven_entries=[(v,str(e.as_expr())) for v,e in W],
             compact_indices=[x[0] for x in E],ambient_from_canonical=[[[str(c.as_expr()) for c in r] for r in a] for a in G])
    Path('audit_F_DPS201_reparam_local_diagonal_result.json').write_text(json.dumps(obj,indent=2)+'\n')
    print('punctured matrix multiplication over Q(u)',perm,flush=True)
if __name__=='__main__':run()
