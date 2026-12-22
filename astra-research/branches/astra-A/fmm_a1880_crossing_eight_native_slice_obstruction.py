"""Audit rank-one slice span and the complementary marginal costs for k=8."""
from fmm_a1870_exact_nine_saturated_sector_screen import *
from fmm_a1823_affine_near_block_koszul_robustness import rr
def sector(T,C,a,b,c):
 P=[span(X[a]for X in T),span(X[b]for X in T),C];W=tensor([[coordinate_target(Z,X[j])for j,Z in zip((a,b,c),P)]for X in T])
 NA,NB,NC=map(len,P);M=[sp.Matrix(NB,NC,lambda i,j:sp.Rational(W.get((k,i,j),0)))for k in range(NA)]
 X=sp.symbols('p q r s')[:NA-1];C0=[]
 for h in range(NA):
  x=iter(X);q=[sp.Integer(1)if j==h else next(x) for j in range(NA)]
  V=sum((z*V0 for z,V0 in zip(q,M)),sp.zeros(NB,NC))
  G=sp.groebner([V.extract(i,j).det()for i,j in it.product(it.combinations(range(NB),2),it.combinations(range(NC),2))],*X)
  A=[sp.Poly(G.reduce(v)[1],*X)for v in q];L=set(k for a0 in A for k,v in a0.terms())
  C0.extend([[a0.coeff_monomial(k)for a0 in A]for k in L])
 D=sp.Matrix(C0)if C0 else sp.zeros(0,NA)
 N=[sum((q*M0 for q,M0 in zip(z,M)),sp.zeros(NB,NC))for z in D.rowspace()]
 return W,(NA,NB,NC),P,N
def check(F,axis):
 a,b,c=axis;C=span(T[c]for U in F for T in U)
 D=[sector(U,C,a,b,c)for U in F]
 S1=[]
 # B is a disjoint sum between the two sectors, C common.
 D0={};N=[];x0=y0=0
 for (V,d,P,Y) in D:
  for (x,y,z),q in V.items():D0[x+x0,y+y0,z]=q
  for W in Y:
   M=sp.zeros(sum(Y0[1][1]for Y0 in D),len(C));M[y0:y0+d[1],:]=W;N.append(M)
  x0+=d[0];y0+=d[1]
 n0=len(N);b0=y0;c0=len(C)
 NC=span({j:Q(str(v))for j,v in enumerate(R)if v}for V in N for R in V.tolist())
 NB=span({j:Q(str(v))for j,v in enumerate(R)if v}for V in N for R in V.T.tolist())
 TF=[[[{x:1},{y:1},{z:q}][i]for i in range(3)]for (x,y,z),q in D0.items()]
 def cut(j,V):
  Q0=pivots(V);F0=[[residue(U,Q0)if h==j else U for h,U in enumerate(V0)]for V0 in TF]
  return compact(tensor([U for U in F0 if all(U)]))[1]
 return dict(shape=[x0,b0,c0],native_span_upper=n0,marginal_N=[len(NB),len(NC)],after_B_native_cut=cut(1,NB),after_C_native_cut=cut(2,NC),sector_dims=[z[1]for z in D])
def main():
 S,I,_,_=frame();H=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 R=[]
 for i in range(3):
  F=[[S[k]for k in J]for J in (H[i],H[i+3])]
  d=[len(span(U[j]for V in F for U in V))for j in range(3)]
  W=check(F,[d.index(k)for k in (8,6,4)]);print('full',i,W,flush=True)
  R.append(dict(E=None,block=i,**W))
 for J,t,k,g,w,K,W,d in targets():
  if J[0]<100:continue
  old=[len(span(S[i][h]for i in g))for h in range(3)];F=make(S,g,w,t['c'])
  W=check(F,[old.index(k)for k in (8,6,4)]);print(J,t['c'],W,flush=True)
  R.append(dict(E=J,block=k,cut=t['c'],**W))
 with open('FMM-A1880-crossing-eight-native-slice-obstruction-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
