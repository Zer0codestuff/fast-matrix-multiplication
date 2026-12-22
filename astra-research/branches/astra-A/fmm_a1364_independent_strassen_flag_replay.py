"""Separate exact verification of scalar peelings, flag gauges and Strassen rigidity."""
from pathlib import Path
import itertools as it,json
import sympy as s
def read(n):return json.loads(Path(n).read_text())
def tensor(W):return {tuple(t):s.Rational(z)for t,z in W}
def check_minor(M,D):
    assert M.extract(D['rows'],D['cols']).det()==s.Rational(D['det'])!=0

def check_strassen(P):
    S=[
      ([1,0,0,1],[1,0,0,1],[1,0,0,1]),
      ([0,0,1,1],[1,0,0,0],[0,0,1,-1]),
      ([1,0,0,0],[0,1,0,-1],[0,1,0,1]),
      ([0,0,0,1],[-1,0,1,0],[1,0,1,0]),
      ([1,1,0,0],[0,0,0,1],[-1,1,0,0]),
      ([-1,0,1,0],[1,1,0,0],[0,0,0,1]),
      ([0,1,0,-1],[0,0,1,1],[1,0,0,0])]
    for i,j,k in it.product(range(4),repeat=3):
        a,b=divmod(i,2);c,d=divmod(j,2)
        assert sum(u[i]*v[j]*w[k]for u,v,w in S)==int(b==c and k==2*a+d)
    for Z in P:
        p,q=Z['pair'];D=[s.Matrix(t[p])*s.Matrix(t[q]).T for t in S]
        N=s.Matrix.hstack(*(s.Matrix(list(A))for A in D))
        I=list(it.combinations(range(4),2));J=list(it.combinations(range(7),2))
        def mix(a,b,r,c):
            i,j=r;k,l=c
            return a[i,k]*b[j,l]+b[i,k]*a[j,l]-a[i,l]*b[j,k]-b[i,l]*a[j,k]
        K=s.Matrix([[mix(D[i],D[j],a,b)for i,j in J]for a,b in it.product(I,repeat=2)])
        check_minor(N,Z['dict_minor']);check_minor(K,Z['cross_minor'])

def peel(T,D,proof):
    for A in proof:
        F=[{int(i):s.Rational(z)for i,z in A['factors'][str(h)].items()}for h in range(3)]
        P=T.copy()
        for t in it.product(*(f.keys()for f in F)):
            z=P.get(t,0)-F[0][t[0]]*F[1][t[1]]*F[2][t[2]]
            if z:P[t]=z
            else:P.pop(t,None)
        for h,cc in A['rows']:
            v={int(i):s.Rational(z)for i,z in cc.items()}
            assert sum(v.get(i,0)*z for i,z in F[h].items())
            M={}
            for t,z in P.items():
                u=(*t[:h],*t[h+1:]);M[u]=M.get(u,0)+v.get(t[h],0)*z
            assert not any(M.values())
        J=[{a:i for i,a in enumerate(j)}for j in A['projection']]
        T={tuple(p[i]for p,i in zip(J,t)):z for t,z in P.items()if all(i in p for p,i in zip(J,t))}
        assert T==tensor(A['residual']);D=list(map(len,J));assert D==A['shape']
    return T,D
def build(W,n):
    V=s.zeros(n)
    for i,j,z in W:V[i,j]=s.Rational(z)
    return V
def matrices(T,D):
    h=D.index(4);a,b=(h+1)%3,(h+2)%3
    return [s.Matrix(8,8,lambda i,j:T.get(tuple({a:i,b:j,h:k}[u]for u in range(3)),0))for k in range(4)]

def check_flags(M,F,Z,R):
    W=M[0]+2*M[1]+3*M[2]+7*M[3];assert W.det()
    G=build(F['inverse_left'],8);J=build(F['inverse_right'],8)
    assert G.det() and G*J==W
    assert all(G*A*J==B for A,B in zip(Z,M))
    C=[A*B-B*A for A,B in it.combinations(Z,2)]
    # Explicit common supports certify dimensions 6 and 2, no pivot computation needed for upper.
    assert all(A[:2,:2].is_diagonal()and A[6:,6:].is_diagonal()and A[2:,:2]==s.zeros(6,2)and A[6:,:6]==s.zeros(2,6)for A in Z)
    assert all(A[:,:2]==s.zeros(8,2)and A[6:,:]==s.zeros(2,8)for A in C)
    assert max(A.rank()for A in C)==6
    U=[s.Matrix([A[j,j]for A in Z])for j in (0,1,6,7)]
    assert all(s.Matrix.hstack(a,b).rank()==2 for a,b in it.combinations(U,2))
    X=[build(V,2)for V in F['middle']]
    assert all(A[2:6,2:6]==s.diag(B,B)for A,B in zip(Z,X)) and s.Matrix([list(v)for v in X]).det()
    P=s.eye(8);P[:2,2:6]=s.Matrix([[s.Rational(z)for z in row]for row in R['p']])
    P[2:6,6:]=s.Matrix([[s.Rational(z)for z in row]for row in R['q']])
    Y=[P.inv()*A*P for A in Z]
    assert all(A[:2,2:6]==s.zeros(2,4)and A[2:6,6:]==s.zeros(4,2)for A in Y)
    for A in R['tail']:
        j,k=A['pair'];V=s.Matrix([[B[j,j],B[6+k,6+k],B[j,6+k]]for B in Y])
        assert V==s.Matrix([[s.Rational(z)for z in row]for row in A['matrix']])
        check_minor(V,A['minor'])
    return len(R['tail'])
def main():
 H={A['index']:A for A in read('FMM-A1320-one-plus-core-flattten-bounds.json')}
 P=read('FMM-A1363-strassen-flag-exact-tail-obstruction-result.json')
 check_strassen(P['loci'])
 X=tensor(H[12]['compact_tensor']);Y=tensor(H[18]['compact_tensor'])
 Z={(k,i,j):t*(-1)**(int(k in {3,4,6})+int(j in {0,1,3}))for (i,j,k),t in X.items()}
 assert Z==Y
 P0={A['idx']:A for A in read('FMM-A1360-rectangular-native-scalar-splits-result.json')}
 P1={A['idx']:A for A in read('FMM-A1361-strassen-flag-lift-context-result.json')}
 R={}
 for A in P['core']:
    i=A['idx']
    L=P0[i]['pins'];T,D=peel(tensor(H[i]['compact_tensor']),H[i]['shape'],L)
    F=P1[i];Z=[build(W,8)for W in F['canonical']]
    R[i]=dict(scalar_peels=len(L),tail_minors=check_flags(matrices(T,D),F,Z,A))
    print(i,R[i],flush=True)
 with Path('FMM-A1364-independent-strassen-flag-replay-result.json').open('x')as file:json.dump(dict(core=R,rotation_12_to_18=True,strassen_unit_cross_minors=True),file,indent=2)
if __name__=='__main__':main()
