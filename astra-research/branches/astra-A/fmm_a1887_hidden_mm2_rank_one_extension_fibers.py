"""Exact projective rank-one fibers in the extracted eleven-pair span."""
from fmm_a1884_hidden_mm2_exact_154_seeds import *
from fmm_a1860_native_quadric_secant_rank_nine_screen import ker
def column(B,U):
 v0=coordinate_target(B,U);assert v0 is not None
 return sp.Matrix([sp.Rational(v0.get(i,0))for i in range(len(B))])
def gd_minor(A,n,t):
 g=sp.Poly(0,t,domain=sp.QQ)
 for I in it.combinations(range(A.rows),n):
  for J in it.combinations(range(A.cols),n):
   z=A.extract(I,J).det(method='domain-ge')
   if not z:continue
   g=sp.gcd(g,sp.Poly(z,t,domain=sp.QQ))
   if g.degree()==0:return g
 return g

def run(k):
 S,I,_,_=frame();H=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 F=[[S[k0]for k0 in J]for J in (H[k],H[k+3])];d0=[len(span(X[j]for U in F for X in U))for j in range(3)];A=[d0.index(k)for k in (8,6,4)]
 atoms,(E,N,ax)=materialize(F,A);b,c=ax[1:]
 B=E[1]+[N[0][1],N[2][1]];C=E[2]
 T=[(column(B,F[b]),column(C,F[c]))for F in atoms[:7]]
 M=sp.Matrix.hstack(*[sp.kronecker_product(U[:4,0],V)for U,V in T]);assert M.rank()==7 and M.rows==16
 Q0=ker(M.T,16).T
 O=[];allpoints=[]
 # In either outside mode, C-line must lie in the native 2D C-plane;
 # these two planes have direct sum, so simultaneous outside coefficients cannot occur.
 P=[(column(B,F[1]),column(C,F[2]))for F in N];assert sp.Matrix.hstack(*[V for U,V in P]).rank()==4
 for j,(A0,A1) in enumerate((P[:2],P[2:])):
  t=sp.Symbol('t');L=[]
  for u,v in ((1,t),(0,1)):
   U0,V0=A0;U1,V1=A1
   assert all(Ai[4+1-j,0]==0 and Ai[4+j,0] for Ai in (U0,U1))
   V=u*V0+v*V1
   D=sp.Matrix.hstack(*[Q0*sp.kronecker_product(sp.eye(4)[:,s],V)for s in range(4)])
   H=Q0*(u*sp.kronecker_product(U0[:4,0],V0)/U0[4+j,0]+v*sp.kronecker_product(U1[:4,0],V1)/U1[4+j,0])
   n=D.rank();f=gd_minor(D,n,t);g=gd_minor(D.row_join(H),n+1,t)
   assert u==0 or g
   cases=[0]if u==0 else set(sp.polys.polytools.intervals((f*g).as_expr(),eps=sp.Rational(1,100)))if False else (sorted(set(sp.polys.polytools.ground_roots((f*g).as_expr()))) if u!=0 else [0])
   print(k,j,'aff' if u else 'inf','generic',n,'rankdrop',f.as_expr(),'aug minors',g.as_expr(),'rational',cases,flush=True)
   V1=[]
   for r in cases:
    D0=D.subs(t,r);H0=H.subs(t,r)
    if D0.row_join(H0).rank()>D0.rank():continue
    BP,par=D0.gauss_jordan_solve(H0);U=BP.subs(dict.fromkeys(par,0))
    assert D0*U==H0
    z=sp.Matrix([*list(U),int(j==0),int(j==1)]);q=V.subs(t,r)
    dyad=sp.kronecker_product(z,q)
    V1.append(dict(q=list(map(str,q)),b=list(map(str,z)),kernel=[list(map(str,k))for k in D0.nullspace()]))
    allpoints.append(dyad)
   L.append(dict(chart='aff'if u else'inf',rank=n,rankdrop=str(f.as_expr()),augmented_minors=str(g.as_expr()),rational=V1))
  O.append(L)
 return O,allpoints,P,T
def main():
 R=[]
 for k in range(3):
  O,V,N,T=run(k)
  R.append(dict(block=k,outside=O,finite_representatives=len(V)))
 with open('FMM-A1887-hidden-mm2-rank-one-extension-fibers-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
