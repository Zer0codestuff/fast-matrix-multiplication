"""Reconstruct all three new physical width14 cores and force the same
two 4x4 flags after two clean pins and one nuisance-free projection."""
from pathlib import Path
import itertools as it,json
import sympy as sp
def read(f):
 return [[[ (i,sp.Rational(z))for i,z in U]for U in X]for X in json.loads(Path(f).read_text())['formula']]
def mat(U):
 f=dict(U)
 return sp.Matrix([f.get(i,0)for i in range(36)])
def product(S):
 D={}
 for X in S:
    for (i,u),(j,v),(k,w)in it.product(*X):D[i,j,k]=D.get((i,j,k),0)+u*v*w
 return {i:u for i,u in D.items()if u}
def scalar(a,b):
 v=sp.Matrix.hstack(b).gauss_jordan_solve(a)[0]
 assert len(v)==1 and v[0]
 return v[0]
def relative(A,B):
 X=sp.Matrix.hstack(*A);Y=sp.Matrix.hstack(*B)
 return X.gauss_jordan_solve(Y)[0]
def witness(lane,swap,eps):
 c,l,d,u=sp.symbols('c l d u');w=sp.symbols('w');X=[x for x in (c,l,d,u)]
 K=sp.Matrix([[-l,l+d],[-c,c+u]])
 def form(s):
    A=sp.Matrix([[c+l,0,0,0],[c,w-l-d,l+d,0],[0,d-w,0,0],[-c,-c,c+u,0],[0,s*w,0,l+d]])
    P=sp.Matrix([[1,0,0,0,0],[0,1,1,0,0],[0,0,0,1,0],[0,0,s,0,1]])
    M=P*A
    assert all(not A.has(w)for A in M)
    B0=sp.Matrix([[1,0,0,0],[1,1,0,0],[0,0,1,0],[0,s,0,1]])
    B1=sp.Matrix([[1,1,0,0],[0,1,0,s],[0,0,1,-s],[0,0,0,1]])
    N=B0.inv()*M*B1.inv().T
    expected=sp.diag(c+l,K,l+d);expected[3,0]=s*l
    assert sp.simplify(N-expected).is_zero_matrix
    return N
 N=form(eps[0]);N1=form(eps[1]).subs(dict(zip(X,swap*sp.Matrix(X))),simultaneous=True)
 S0=sp.Matrix([[0,1],[1,0]]);S1=sp.Matrix([[1,0],[1,-1]])
 assert N1[1:3,1:3]==lane*S0*K*S1
 M0=sp.diag(N,N1)
 def ev(f):return M0.subs(dict(zip(X,f)))
 rr=next(f for f in it.product(range(1,5),repeat=4)if ev(f).det())
 J=ev(rr).inv();D=[ev(e)*J for e in sp.eye(4).tolist()]
 U=[sum((x*M for x,M in zip(f,D)),sp.zeros(8))for f in it.product((0,1,-1),repeat=4)if any(f)]
 F0,K0=next((M,N)for M,N in it.combinations(U,2)if (M*N-N*M).rank()==6)
 C=F0*K0-K0*F0
 assert all(not M[r,j]for M in D for r in (0,4)for j in range(8)if r!=j)
 assert all(not M[r,j]for M in D for j in (3,7)for r in range(8)if r!=j)
 E0=[sp.Matrix([M[i,i]for M in D])for i in (0,3,4,7)]
 assert all(sp.Matrix.hstack(a,b).rank()==2 for a,b in it.combinations(E0,2))
 F=[sp.Matrix.hstack(E0[2*i],E0[2*i+1],sp.Matrix([M[3+4*i,4*i]for M in D])).rank()for i in (0,1)]
 assert F==[3,3]
 P0=[(i,j,str(C[i,j]))for i,j in it.product(range(8),repeat=2)if C[i,j]]
 return dict(reference=list(rr),commutator_rank=6,commutator=P0,far_rank=F,gauges=True)
def rigid():
 S=[
 ([1,0,0,1],[1,0,0,1],[1,0,0,1]),
 ([0,0,1,1],[1,0,0,0],[0,0,1,-1]),
 ([1,0,0,0],[0,1,0,-1],[0,1,0,1]),
 ([0,0,0,1],[-1,0,1,0],[1,0,1,0]),
 ([1,1,0,0],[0,0,0,1],[-1,1,0,0]),
 ([-1,0,1,0],[1,1,0,0],[0,0,0,1]),
 ([0,1,0,-1],[0,0,1,1],[1,0,0,0])]
 assert all(sum(a[i]*b[j]*c[k]for a,b,c in S)==int(i%2==j//2 and k==2*(i//2)+j%2)for i,j,k in it.product(range(4),repeat=3))
 H=[]
 for h,g in it.combinations(range(3),2):
    X=[sp.Matrix(T[h])*sp.Matrix(T[g]).T for T in S]
    J=list(it.combinations(range(4),2));K=[]
    for a,b in it.product(J,repeat=2):
       K.append([(X[i]+X[j]).extract(a,b).det()for i,j in it.combinations(range(7),2)])
    assert sp.Matrix(K).rank()==21 and sp.Matrix.hstack(*(sp.Matrix(list(V))for V in X)).rank()==7
    H.append([h,g,21,7])
 return H
def main():
 P=read('FMM-A1538-inner-sequential-v2-3-r153.json')
 Q=read('FMM-A1725-six-reciprocal-contacts-t1-r153.json')
 E=json.loads(Path('FMM-A1710-six-glues-exact-normal-form-and-robust-rank-result.json').read_text())['gauges']
 H=json.loads(Path('FMM-A1726-reciprocal-seed-one-plus-frontier-result.json').read_text())['peels']
 R=[]
 for j in range(3):
    I=next(z['literal']for z in H if len(z['literal'])==14 and E[j]['I'][0]in z['literal'])
    assert product([P[i]for i in I])==product([Q[i]for i in I])
    G=[];used=set()
    for k in (j,j+3):
       z=E[k];A=z['axes'];L=z['I']
       assert A==E[j]['axes'];used.update(L)
       F=[[mat(P[i][t])*sp.Rational(z['scales'][h][s])for h,t in enumerate(A)]for s,i in enumerate(L)]
       x,y,cl=F[0];p,bz,_=F[1];ap,byz,c=F[2];q,z0,d=F[3]
       a=ap+p;b=bz+z0;l=cl-c
       matches=[]
       for i in set(I)-used:
          B=[mat(P[i][h])for h in A]
          if sp.Matrix.hstack(B[0],a).rank()==1 and sp.Matrix.hstack(B[1],b).rank()==1:matches.append((i,B))
       assert len(matches)==1
       i,(Z,T,W)=matches[0];used.add(i)
       u=W*scalar(Z,a)*scalar(T,b)
       G.append((A,x,p,q,a,y,z0,b,c,l,d,u))
    M=[]
    for A,x,p,q,a,y,z,b,c,l,d,u in G:
       extra=[]
       for i in set(I)-used:
          X,Y,Z=[mat(P[i][h])for h in A]
          if sp.Matrix.hstack(Z,l+d).rank()==1:extra.append((i,X,Y,Z))
       assert len(extra)==1
       i,X,Y,Z=extra[0];used.add(i);F=X*scalar(Z,l+d)
       outs=[]
       for i in set(I)-used:
          Po,Bo,Co=[mat(P[i][h])for h in A]
          for ep in (-1,1):
             if sp.Matrix.hstack(Po,p-q+ep*F).rank()==1 and sp.Matrix.hstack(Bo,z).rank()==1:outs.append((i,Po,Bo,Co,ep))
       assert len(outs)==1
       i,Po,Bo,Co,ep=outs[0];used.add(i)
       W=Co*scalar(Po,p-q+ep*F)*scalar(Bo,z)
       M.append(([x,p,q,a,F],[y,z,b,Y],[c,l,d,u],W,i,ep))
    assert set(I)==used
    assert [sp.Matrix.hstack(*M[0][h],*M[1][h]).rank() for h in range(3)]==[10,8,4]
    assert sp.Matrix.hstack(*M[0][2],M[0][3],M[1][3]).rank()==6
    swap=relative(M[0][2],M[1][2])
    s=swap[0,2]
    assert s in (1,-1) and swap==s*sp.Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])
    # Swap is symmetric here: c',l',d',u' columns identify the simultaneous argument substitution.
    G0=witness(-s,swap,[V[-1]for V in M])
    print(j,'physical possible width14',I,'two outside slices',[V[-2]for V in M],'independent flag',G0['reference'],flush=True)
    R.append(dict(indices=I,axes=E[j]['axes'],outside=[V[-2]for V in M],eps=[V[-1]for V in M],swap_sign=str(s),**G0))
 with Path('FMM-A1728-reciprocal14-exact-strassen-tail-replay-result.json').open('x')as file:json.dump(dict(physical=R,strassen=rigid()),file,indent=2)
if __name__=='__main__':main()
