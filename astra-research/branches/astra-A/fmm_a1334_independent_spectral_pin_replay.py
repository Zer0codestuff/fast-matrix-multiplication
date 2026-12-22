"""Independent exact replay for the three-pin lower bound on width-ten core; imports no branch code."""
from pathlib import Path
from fractions import Fraction
from itertools import product,combinations
import json
from sympy import Matrix, Rational, zeros, eye

def readtensor(rows):
    return {tuple(t):Rational(v)for t,v in rows}

def reductions(D):
    keys=sorted(D); J=[]
    for h in range(3):
        q,r=(h+1)%3,(h+2)%3
        W=sorted({(i[q],i[r])for i in keys});p={v:i for i,v in enumerate(W)}
        H=sorted({i[h]for i in keys});v={x:i for i,x in enumerate(H)}
        B=zeros(len(W),len(H))
        for t,w in D.items(): B[p[t[q],t[r]],v[t[h]]]=w
        J.append([H[j]for j in B.rref()[1]])
    x=[{v:i for i,v in enumerate(j)}for j in J]
    return ({tuple(d[k]for d,k in zip(x,t)):v for t,v in D.items()
             if all(k in d for d,k in zip(x,t))},J)

def project(D,J):
    Q=[{x:i for i,x in enumerate(j)}for j in J]
    return {tuple(d[k]for d,k in zip(Q,t)):v for t,v in D.items()if all(k in d for d,k in zip(Q,t))}

def slices(D,n,h):
    q,r=(h+1)%3,(h+2)%3
    return [Matrix(n,n,lambda i,j:D.get(tuple({h:k,q:i,r:j}[a]for a in range(3)),0))for k in range(n)]

def combination(V,t,reverse=False):
    n=len(V);x=range(n-1,-1,-1)if reverse else range(n)
    return sum((t**i*v for i,v in zip(x,V)),zeros(V[0].rows,V[0].cols))

def minor(V,r):
    j=list(V.rref()[1])[:r]; i=list(V[:,j].T.rref()[1])[:r]
    assert len(i)==len(j)==r
    v=V.extract(i,j).det();assert v
    return dict(rows=i,cols=j,det=str(v))

def comm(A,B):return A*B-B*A

def main():
    H=next(H for H in json.loads(Path('FMM-A1320-one-plus-core-flattten-bounds.json').read_text())if H['index']==59)
    P=json.loads(Path('FMM-A1333-width10-split-forced-cycle-triples-result.json').read_text())
    J=[[28,29,21,34,35,14,15],[35,28,29,21,34,14,15],[21,34,35,28,29,14,15]]
    X=project(readtensor(H['tensor']),J);assert X==readtensor(H['compact_tensor'])
    assert tuple(map(len,reductions(X)[1]))==(7,7,7)
    K=X.copy(); F=[]
    for row in P['forced']:
        U=[]
        for f in row['factors']:
            d=dict(f);U.append(Matrix([Rational(d.get(i,0))for i in range(7)]))
        F.append((row['mode'],U))
        for i,j,k in product(range(7),repeat=3):
            t=(i,j,k);v=K.get(t,0)-U[0][i]*U[1][j]*U[2][k]
            if v:K[t]=v
            else:K.pop(t,None)
    assert K==readtensor(P['residual'])
    assert all(Matrix.hstack(a[h],b[h]).rank()==2 for h in range(3)for (_,a),(_,b)in combinations(F,2))
    checkpoints=[]
    for h,U in F:
        q,r=(h+1)%3,(h+2)%3; M=slices(X,7,h)
        z,T=next((z,T)for z in range(1,10)if (T:=combination(M,z)).det())
        Y=[B*T.inv()for B in M]
        C=[comm(A,B)for A,B in combinations(Y,2)]
        W=Matrix.hstack(*C);Z=Matrix.vstack(*C)
        assert W.rank()==4 and Z.rank()==4
        K0=Matrix.hstack(*Z.nullspace()); L=Matrix.hstack(*W.columnspace())
        assert all(Matrix.hstack(K0,B*K0).rank()==3 and Matrix.hstack(L,B*L).rank()==4 for B in Y)
        A,B=next((A,B)for A,B in combinations([*Y,*(combination(Y,j)for j in range(1,6)),*(combination(Y,j,True)for j in range(1,6))],2)if comm(A,B).rank()==4)
        l=U[r].T*T.inv();k=U[q]
        scale=(l*k)[0];assert scale
        assert all(l*B==U[h][i]*scale*l and B*k==U[h][i]*scale*k for i,B in enumerate(Y))
        assert not any(Z*k) and not any(l*W)
        checkpoints.append(dict(mode=h,t=z,ref_det=str(T.det()),pairing=str(scale),comm_minor=minor(comm(A,B),4)))
    J0=[[0,1,2,3,4],[0,1,2,4,3],[0,3,1,2,4]]
    W=project(K,J0);assert W==readtensor(P['compact'])
    assert tuple(map(len,reductions(W)[1]))==(5,5,5)
    M=slices(W,5,0);T=combination(M,2);assert T.det()
    Y=[A*T.inv()for A in M];C=comm(Y[0],Y[4]);assert C.rank()==3
    result=dict(core_index=H['index'],indices=H['indices'],pivots=J,residual_pivots=J0,
                spectral_flags=checkpoints,residual_ref_det=str(T.det()),residual_minor=minor(C,3))
    with Path('FMM-A1334-independent-spectral-pin-replay-result.json').open('x')as file:json.dump(result,file,indent=2);file.write('\n')
    print(json.dumps(result),flush=True)
if __name__=='__main__':main()
