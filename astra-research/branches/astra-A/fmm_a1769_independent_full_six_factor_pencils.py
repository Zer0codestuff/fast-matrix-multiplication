"""Independent 6-variable test: remove all other coefficient columns one
transfer at a time; bound residual pencils by certified literal minors."""
from pathlib import Path
import collections as co,json,itertools as it,math
from fractions import Fraction as Q
import sympy as sp
from flint import fmpq_mat
from fmm_a1724_six_parameter_shared_contact_family import make
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer
def add(U,V,c=1):
 for k,v in V.items():
    w=U.get(k,0)+c*v
    if w:U[k]=w
    else:U.pop(k,None)
def modout(B):
 P={}
 def elim(X):
    r=X.copy()
    for i,W in P.items():
       if i in r:add(r,W,-r[i])
    return r
 for X in B:
    R=elim(X)
    if R:
       q=min(R);a=R[q];P[q]={i:z/a for i,z in R.items()}
 return P,elim
def make_blocks(h,reciprocal):
 S,H=make();T=[[(U,{},0)for U in W]for W in S];J={}
 for v in H:
    j=v['j'];J.update({i:j for i in v['I']})
    for i,W in zip(v['I'],v['V']):
       for a,(u,w)in zip(v['axis'],W):
          d=0 if not w else (-1 if reciprocal and j>=3 else 1)
          T[i][a]=(u,w,d)
 Z=co.defaultdict(list);p,q=(h+1)%3,(h+2)%3
 for i,W in enumerate(T):
    U,V=W[p],W[q];C=co.defaultdict(dict)
    for (a,e),(b,f)in it.product(zip(U[:2],(0,U[2])),zip(V[:2],(0,V[2]))):
       add(C[e+f],outer(a,b))
    # Pure projective rescalings are allowed; preserve all singular branch restrictions.
    C={e:X for e,X in C.items()if X}
    if not C:raise RuntimeError('zero column')
    d=min(C);C={e-d:X for e,X in C.items()}
    J0=-1 if len(C)==1 else (J[i]%3 if reciprocal else J[i])
    # Some projectively constant columns have a nontrivial scalar polynomial.
    if J0>=0:
       h0=next(iter(C));q0=C[h0];k=min(q0)
       if all({j:v/q0[k]*X.get(k,0)for j,v in q0.items()if X.get(k,0)}==X for X in C.values()):
          t=sp.Symbol('t');f=sp.Poly(sum(sp.Rational(X[k])*t**e for e,X in C.items()),t).monic()
          B=f.factor_list()[1]
          assert all(str(a.as_expr()) in ('t','t + 1')for a,b in B)
          J0=-1;C={0:q0}
    Z[J0].append((i,C))
 return Z
def det(M):
 return Q(str(fmpq_mat([[str(q)for q in row]for row in M]).det()))
def poly2str(U):
 t=sp.Symbol('t');return str(sp.Poly.from_list(list(reversed(U)),t).as_expr())
def new_pencil_good(cols):
 K=sorted(set().union(*(X.keys()for V in cols for X in V.values())))
 if not K:return 0,[],[],None
 A=[[sum(U.get(k,0)for U in V.values())for V in cols]for k in K]
 P,_=modout([dict((i,v)for i,v in enumerate(W)if v)for W in A]);r=len(P)
 if r<len(cols):return r,[],[],None
 # Select *original* coordinate rows without tracking Gaussian row combinations.
 L=[];R=[]
 for k,V in zip(K,A):
    Y=dict((i,v)for i,v in enumerate(V)if v)
    if len(modout([*L,Y])[0])>len(L):L.append(Y);R.append(k)
    if len(R)==len(cols):break
 n=len(cols);deg=sum(max(V)for V in cols)
 pts=[det([[sum(U.get(k,0)*Q(t)**e for e,U in V.items())for V in cols]for k in R])for t in range(deg+1)]
 # Independent determinant interpolation via exact finite differences.
 val=[];A=pts.copy()
 while A:
    val.append(A[0]);A=[b-a for a,b in zip(A,A[1:])]
 co0=[Q(0)]*(deg+1);basis=[Q(1)]
 for i,c in enumerate(val):
    for j,z in enumerate(basis):co0[j]+=c*z
    nxt=[Q(0)]*(len(basis)+1)
    for j,z in enumerate(basis):
       nxt[j]-=i*z/(i+1);nxt[j+1]+=z/(i+1)
    basis=nxt
 t=sp.Symbol('t');p=sp.Poly.from_list(list(reversed(co0)),t)
 assert p.eval(-2)==det([[sum(U.get(k,0)*Q(-2)**e for e,U in V.items())for V in cols]for k in R])
 parts=[[str(x.as_expr()),int(e)]for x,e in p.factor_list()[1]]
 return n,R,parts,poly2str(co0)
def work():
 H=[]
 for rk in (False,True):
    for h in range(3):
       Z=make_blocks(h,rk);R=[]
       P,_=modout([U for i,W in Z[-1]for U in W.values()])
       assert len(P)==len(Z[-1])
       for j in sorted(k for k in Z if k>=0):
          P,reduce=modout([U for l,V in Z.items()if l!=j for i,W in V for U in W.values()])
          D=[{e:reduce(U)for e,U in W.items()}for i,W in Z[j]]
          r,J,p,f=new_pencil_good(D)
          X=dict(block=j,n=len(D),quotient=len(P),r_at_1=r,selected_coordinates=J,irreducibles=p,verified_everywhere=r==len(D) and all(t in ('t','t + 1')for t,e in p),det=f)
          R.append(X);print(rk,h,j,r,len(D),p,flush=True)
       H.append(dict(reciprocal=rk,axis=h,data=R))
 with Path('FMM-A1769-independent-full-six-factor-pencils-result.json').open('x')as file:json.dump(H,file,indent=2)
if __name__=='__main__':work()
