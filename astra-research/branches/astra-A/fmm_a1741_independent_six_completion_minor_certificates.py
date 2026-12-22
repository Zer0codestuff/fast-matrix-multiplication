"""Reparse physical formulas, verify the eight pin identities with no flag proof,
and expand one constant nonzero 6-minor in each full affine residual."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
def file(x):return json.loads(Path(x).read_text())
def data():
 return [[{i:sp.Rational(z)for i,z in U}for U in O]for O in file('FMM-A1725-six-reciprocal-contacts-t1-r153.json')['formula']]
def expand(S):
 T={}
 for O in S:
    for (i,u),(j,v),(k,z)in it.product(*(U.items()for U in O)):
       P=(i,j,k);w=T.get(P,0)+u*v*z
       if w:T[P]=w
       else:T.pop(P,None)
 return T
def apply(T,M,h):
 Z=co.defaultdict(lambda:sp.Rational(0));C=[[(j,M[j,i])for j in range(M.rows)if M[j,i]]for i in range(M.cols)]
 for i,z in T.items():
    for k,w in C[i[h]]:Z[(*i[:h],k,*i[h+1:])]+=z*w
 return {i:z for i,z in Z.items()if z}
def axis_pivots(X):
 # Use stored original sparse column insertion order, and explicit exact
 # echelon normalization independently of the original dependencies code.
 P=[]
 for h in range(3):
    i,j=(h+1)%3,(h+2)%3;A=co.defaultdict(dict)
    for t,z in X.items():A[t[i],t[j]][t[h]]=z
    U={};J=[]
    for V in A.values():
       W=sp.Matrix([V.get(i,0)for i in range(36)])
       while any(W):
          k=next(i for i,v in enumerate(W)if v)
          if k in U:W-=W[k]*U[k]
          else:
             U[k]=W/W[k];J.append(k);break
    P.append(J)
 return P
def matrix(U):return sp.Matrix(U).applyfunc(sp.Rational)
def main():
 S=data();P=file('FMM-A1738-new-10cubed-two-flag-clean-pins-result.json')
 Q=file('FMM-A1739-new-10cubed-eight-pin-completion-shape-result.json')
 W=file('FMM-A1740-eight-pin-rank5-completion-ideal-result.json')
 known=[(8,19,-4),(8,13,9),(8,12,3),(7,6,8),(7,14,60),(7,1,36)]
 R=[]
 for g,k,t,(j0,k0,z0)in zip(P,Q,W,known):
    assert g['I']==k['I']==t['I']
    T=expand([S[i]for i in g['I']]);perm=axis_pivots(T)
    m=[{i:j for j,i in enumerate(p)}for p in perm]
    T={tuple(m[h][i]for h,i in enumerate(p)):z for p,z in T.items()if all(i in m[h]for h,i in enumerate(p))}
    x=g['regular_axis'];b=k['h_right'];c=k['h_left']
    L=g['left'];N=g['right'];root=sp.Matrix.hstack(*(matrix(p['paired'][x])for p in L+N))
    assert root.rank()==7
    for p in L+N:
       h=p['h'];ell=matrix(p['functional']);A=[matrix(v)if v is not None else None for v in p['paired']]
       D=co.defaultdict(lambda:sp.Rational(0))
       for i,z in T.items():D[(*i[:h],*i[h+1:])]+=ell[i[h]]*z
       a,g0=[i for i in range(3)if i!=h]
       assert all(D[i,j]==A[a][i]*A[g0][j]for i,j in it.product(range(10),repeat=2))
    Pro={}
    for h,A,B in ((b,N,L),(c,L,N)):
       U=sp.Matrix.vstack(*(matrix(p['functional']).T for p in A))
       J=sp.Matrix.hstack(*(matrix(p['paired'][h])for p in B))
       assert J.rank()==U.rank()==4 and (U*J).is_zero_matrix
       for f in U.nullspace():
          if J.cols==6:break
          K=J.row_join(f)
          if K.rank()>J.cols:J=K
       p=list(U.rref()[1]);Y=sp.eye(10)[:,p]*U[:,p].inv()
       Pro[h]=J.row_join(Y).inv()[:6,:]
       assert all(Pro[h]*matrix(v['paired'][h])==sp.eye(6)[:,i]for i,v in enumerate(B))
    E=root[:,[i for i in range(8)if i!=k['removed_basis_pin']]]
    for v in sp.eye(10).columnspace():
       if E.cols==10:break
       z=E.row_join(v)
       if z.rank()>E.cols:E=z
    Pro[x]=E.inv();F=Pro[x]*root
    for h in range(3):T=apply(T,Pro[h],h)
    M=sp.zeros(10,36);u=sp.symbols('w0:48')
    for p,z in T.items():M[p[x],6*p[b]+p[c]]=z
    assert M==matrix(k['T'])and F==matrix(k['A'])
    for s in range(8):
       for j in range(6):
          c0=6*s+j if s<4 else 6*j+s-4
          M[:,c0]+=F[:,s]*u[6*s+j]
    rows=[*t['rows'],j0];cols=[*t['cols'],k0]
    V=M.extract(rows,cols);D0=sp.Rational(0);count=0
    for p in it.permutations(range(6)):
       v=sp.prod(V[i,p[i]]for i in range(6))
       if not v:continue
       count+=1
       D0+=v*(-1)**sum(p[i]>p[j]for i in range(6)for j in range(i+1,6))
    det=sp.expand(D0);assert det==z0
    print(k['I'][0],'constant paired-flattening 6-minor',det,'nonzero Leibniz terms',count,flush=True)
    R.append(dict(I=k['I'],rows=rows,cols=cols,constant=str(det),nonzero_terms=count))
 with Path('FMM-A1741-independent-six-completion-minor-certificates-result.json').open('x')as out:json.dump(R,out,indent=2)
if __name__=='__main__':main()
