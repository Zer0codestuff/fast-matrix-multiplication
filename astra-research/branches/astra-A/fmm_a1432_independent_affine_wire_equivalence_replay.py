"""Recompute the affine-completion equivalence using exact dense linear algebra."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp

def read(n):return json.loads(Path(n).read_text())
def data(W):return {tuple(t):sp.Rational(z)for t,z in W}
def sm(A): return sp.Matrix([[sp.Rational(z)for z in row]for row in A])
def subproject(T,I):
    N=[{i:j for j,i in enumerate(r)}for r in I]
    return {tuple(n[i]for n,i in zip(N,t)):v for t,v in T.items()if all(i in n for i,n in zip(t,N))}
def verify_peel(T,H):
    for A in H:
        V=[list(map(sp.Rational,z))for z in A['terms']]
        W=dict(T)
        for t in it.product(*(range(len(u))for u in V)):
            a=W.get(t,0)-sp.prod(u[i]for u,i in zip(V,t))
            if a:W[t]=a
            else:W.pop(t,None)
        for h,z in A['duals']:
            z=list(map(sp.Rational,z));assert sum(a*b for a,b in zip(z,V[h]))
            Q=co.defaultdict(lambda:sp.Integer(0))
            for t,a in W.items():Q[(*t[:h],*t[h+1:])]+=a*z[t[h]]
            assert not any(Q.values())
        T=subproject(W,A['projection']);assert T==data(A['tensor'])
    return T
def draw(T,a,b,gamma):
    c=3-a-b
    return sp.Matrix(9,9,lambda i,j:sum(z*T.get(tuple({a:i,b:j,c:k}[h]for h in range(3)),0)for k,z in enumerate(gamma)))
def left_data(T):
    L=read('FMM-A1427-seventeen-core-six-pin-wire-geometry-result.json')
    E=[{int(h):sp.Matrix(list(map(sp.Rational,v)))for h,v in A.items()}for A in L['edges']]
    C=[]
    for A in E:
        a,b=sorted(A);c=3-a-b
        V=[sp.Matrix(list(map(sp.Rational,v)))for v in L['clean'][c]]
        D=sp.Matrix.hstack(*(sp.Matrix(list(draw(T,a,b,v)))for v in V))
        x,p=D.gauss_jordan_solve(sp.Matrix(list(A[a]*A[b].T)))
        assert not p
        C.append(sum((z*v for z,v in zip(x,V)),sp.zeros(9,1)))
    return E,C
def right_data(T):
    E=[];C=[]
    for W in read('FMM-A1412-missing-pin-forced-by-clean-slice-result.json'):
        a,b,c=W['axes'];u,v=[sp.Matrix(list(map(sp.Rational,z)))for z in W['pairs']]
        E.append({a:u,b:v});C.append(sp.Matrix(list(map(sp.Rational,W['functional']))))
    return E,C
def clean(T,E,C):
    V=dict(T);P=[None]*3
    for i,A in enumerate(E):
        a,b=sorted(A);c=3-a-b;g=C[i]
        assert draw(T,a,b,g)==A[a]*A[b].T
        assert all(not g.dot(B[c])for B in E if c in B)
        J=[j for j,B in enumerate(E)if c not in B]
        C0=sp.Matrix([list(C[j])for j in J]);assert C0.rank()==2;P[c]=C0
        z,p=C0.gauss_jordan_solve(sp.eye(2)[:,J.index(i)]);x=z.subs(dict.fromkeys(p,0))
        B={**A,c:x}
        for t in it.product(range(9),repeat=3):
            u=sp.prod(B[h][t[h]]for h in range(3))
            if u:
                v=V.get(t,0)-u
                if v:V[t]=v
                else:V.pop(t,None)
    for h,Q in enumerate(P):
        for i in range(Q.rows):
            a,b=(h+1)%3,(h+2)%3
            assert not any(draw(V,a,b,Q[i,:]))
    return V,P
def transform(T,A):
    V=T
    for h,B in enumerate(A):
        Z=co.defaultdict(lambda:sp.Integer(0))
        C=[[(j,B[j,i])for j in range(B.rows)if B[j,i]]for i in range(B.cols)]
        for t,z in V.items():
            for j,u in C[t[h]]:Z[(*t[:h],j,*t[h+1:])]+=z*u
        V={t:z for t,z in Z.items()if z}
    return V
def main():
 P=next(A for A in read('FMM-A1376-two-plus-core-scalar-structures-result.json')if A['idx']==1)
 H=next(A for A in read('FMM-A1426-dense-rankone-scalar-block-peeling-result.json')if A['idx']==1)
 U=verify_peel(data(P['residual']),H['pins']);assert U==data(H['tensor'])
 V=data(read('FMM-A1376-two-plus-core-scalar-structures-result.json')[0]['residual'])
 E,C=left_data(U);F,G=right_data(V)
 U,DU=clean(U,E,C);V,DV=clean(V,F,G)
 A=read('FMM-A1428-clean-six-wire-isotopy-exact-result.json')
 pi=A['perm'];U={tuple(t[i]for i in pi):z for t,z in U.items()};DU=[DU[i]for i in pi];E=[{pi.index(i):v for i,v in W.items()}for W in E]
 X=list(map(sm,A['left_coords']));Y=list(map(sm,A['right_coords']));Z=list(map(sm,A['maps']))
 k={int(i):j for i,j in A['pin_mapping'].items()}
 assert sorted(k.values())==list(range(6))
 for h in range(3):
    K=sp.Matrix.hstack(*DU[h].nullspace());L=sp.Matrix.hstack(*DV[h].nullspace())
    assert (X[h]*K).det()and(Y[h]*L).det()and Z[h].det()
 for i,P in enumerate(E):
    Q=F[k[i]];assert P.keys()==Q.keys()
    for h in P:
        x=Z[h]*X[h]*P[h];y=Y[h]*Q[h]
        assert any(x)and any(y)and sp.Matrix.hstack(x,y).rank()==1
 U0=transform(U,[Z[h]*X[h]for h in range(3)]);V0=transform(V,Y)
 D=sp.Matrix([U0.get(t,0)-V0.get(t,0)for t in it.product(range(7),repeat=3)])
 B=[]
 for A0 in F:
    h=next(h for h in range(3)if h not in A0)
    for j in range(7):
        C={**{g:Y[g]*v for g,v in A0.items()},h:sp.eye(7)[:,j]}
        B.append(sp.Matrix([sp.prod(C[g][t[g]]for g in range(3))for t in it.product(range(7),repeat=3)]))
 H=sp.Matrix.hstack(*B)
 r=H.rank();assert r==A['pair_space_dimension']==H.row_join(D).rank()
 out=dict(exact=True,scalar_peels=3,nuisance_rank=r,completed_core_rank=17)
 with Path('FMM-A1432-independent-affine-wire-equivalence-result.json').open('x')as file:json.dump(out,file)
 print(out,flush=True)
if __name__=='__main__':main()
