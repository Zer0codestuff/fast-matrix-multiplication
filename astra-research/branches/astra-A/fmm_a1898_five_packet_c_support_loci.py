"""Finite projective C cuts for a dim>=3 principal intersection."""
from fmm_a1881_native_slice_annihilator_screen import *

def study(M,F,numvar,ranks,degree):
 x=sp.symbols('p:'+str(numvar-1));ret=[]
 for h in range(numvar):
  a=iter(x);q=sp.Matrix([sp.Integer(1)if j==h else next(a)for j in range(numvar)])
  E=[]
  for A,r in zip(M,ranks):
   T=sp.Matrix.hstack(*[(Z*q if F=='C' else Z.T*q)for Z in A])
   E += [sp.expand(T.extract(I,J).det())for I,J in it.product(it.combinations(range(T.rows),r+1),it.combinations(range(T.cols),r+1))]
  G=sp.groebner(E,*x)
  if list(G)==[1]:ret.append(dict(chart=h,G=['1'],pts=[]));continue
  assert G.is_zero_dimensional or not degree, (F,ranks,h,G)
  sols=sp.solve_poly_system(list(G),*x)if G.is_zero_dimensional else None
  pts=[] if sols is not None else None
  if pts is not None:
   for s in sols:
    w=tuple(q.subs(dict(zip(x,s))));pts.append(w)
    assert all(v.subs(dict(zip(x,s)))==0 for v in E)
  ret.append(dict(chart=h,G=list(map(str,G)),pts=pts))
 return ret

def canon(pts):
 return sorted({tuple(t/next(a for a in p if a) for t in p)for p in pts},key=str)
def mat(A,v):
 return sum((a*m for a,m in zip(v,A)),sp.zeros(*A[0].shape))
def out():
 S,I,_,_=frame();H=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 R=[]
 for k in range(3):
  F=[[S[k0]for k0 in J]for J in (H[k],H[k+3])];d0=[len(span(X[j]for U in F for X in U))for j in range(3)];A=[d0.index(k)for k in (8,6,4)]
  L=prep(F,A);M=[l[0]for l in L]
  b=[study([M[j]],'B',3,[2],True)for j in range(2)]
  C=[study([M[j]],'C',4,[1],True)for j in range(2)]
  common=study(M,'C',4,[2,2],False)
  print('common',k, common,flush=True)
  bs=[canon([pt for D in H0 for pt in D['pts']])for H0 in b]
  cs=[canon([pt for D in H0 for pt in D['pts']])for H0 in C]
  BC=[]
  for j in range(2):
   for pt in bs[j]:
    Wb=[mat(M[j],v)for v in sp.Matrix.hstack(*[Z.T*sp.Matrix(pt)for Z in M[j]]).nullspace()]
    B0=sp.Matrix.hstack(*Wb).columnspace()
    C0=sp.Matrix.vstack(*Wb).T.columnspace()
    BC.append([j,pt,len(Wb),len(B0),len(C0),sp.Matrix.hstack(*C0).T.nullspace()])
  print('B rank<=2',k,BC, 'C rank<=1',cs,flush=True)
  R.append(dict(block=k,B=b,C=C,common=common,BC=BC))
 return R
if __name__=='__main__':
 R=out()
 with open('FMM-A1898-five-packet-c-support-loci-result.json','x')as file:json.dump(R,file,indent=2,default=str)
