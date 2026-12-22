"""Exact principal-kernel chart classification and B-quotient purity checks."""
from fmm_a1898_five_packet_c_support_loci import *

def r1span(M):
 n=len(M);ret=[]
 x=sp.symbols('p:'+str(n-1)); coefficients=[]
 for h in range(n):
  a=iter(x);q=[sp.Integer(1)if j==h else next(a)for j in range(n)]
  T=mat(M,q)
  E=[sp.expand(T.extract(I,J).det())for I,J in it.product(it.combinations(range(T.rows),2),it.combinations(range(T.cols),2))]
  G=sp.groebner(E,*x)
  V=[sp.Poly(G.reduce(Q)[1],*x)for Q in q]
  K=set(m for v in V for m,co in v.terms())
  coefficients.extend([[v.coeff_monomial(m)for v in V]for m in K])
  ret.append(list(map(str,G)))
 return sp.Matrix(coefficients).rank(),ret

def main():
 S,I,_,_=frame();H=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 R=[]
 for k in range(3):
  F=[[S[k0]for k0 in J]for J in (H[k],H[k+3])];d0=[len(span(X[j]for U in F for X in U))for j in range(3)];A=[d0.index(k)for k in (8,6,4)]
  L=prep(F,A);M=[l[0]for l in L]
  for j in range(2):
   C=study([M[j]],'C',4,[1],True)
   pb=study([M[j]],'B',3,[2],True)
   for c in canon([pt for D in C for pt in D['pts']]):
    Ks=[[mat(M[i],v)for v in sp.Matrix.hstack(*[Z*sp.Matrix(c)for Z in M[i]]).nullspace()]for i in [j,1-j]]
    assert list(map(len,Ks))==[3,2]
    assert [sp.Matrix.hstack(*Z).rank()for Z in Ks]==[3,3]
    P,Q=Ks
    y=sp.symbols('x:9');G=sp.Matrix(3,3,y)
    Q0=annih(sp.Matrix.hstack(*[sp.Matrix(list(V))for V in Q]))
    M0=sp.linear_eq_to_matrix([z for V in P for z in Q0*sp.Matrix(list(G*V))],y)[0]
    N0=M0.nullspace()
    Qr1=r1span(Q)[0];assert Qr1==1
    n0=[Q0 for Q0 in L[1-j][1] if Q0*sp.Matrix(c)==sp.zeros(3,1)]
    assert len(n0)==1 and n0[0].rank()==1
    b0=next(n0[0][:,i]for i in range(4)if any(n0[0][:,i]));u0=annih(b0);assert u0.rows==2
    P2=[]
    for b in canon([pt for D in pb for pt in D['pts']]):
     if sp.Matrix.vstack(*[(sp.Matrix(b).T*Z)for Z in P]).rank()>1:continue
     Y=sp.Matrix([b]);Cpn=[Y*M0 for M0 in M[j]];Ct=sp.Matrix.hstack(*[sp.Matrix(list(Q0))for Q0 in Cpn]).columnspace()
     assert len(Ct)==2
     Qt=[u0*U for U in M[1-j]];CB=sp.Matrix.hstack(*[sp.Matrix(list(Q0))for Q0 in Qt]).columnspace()
     assert len(CB)==3
     rank, I0=r1span([sp.Matrix(2,4,tuple(Q0))for Q0 in CB])
     P2.append(dict(B=b,projected_primary_dimension=2,projected_secondary_dimension=3,projected_secondary_R1_span=rank,ideals=I0))
    O=dict(block=k,sector=j,C=c,left_graph_rank=M0.rank(),left_graph_kernels=[list(p)for p in N0],splits=P2)
    print(O,flush=True)
    R.append(O)
 with open('FMM-A1899-five-packet-exceptional-lift-result.json','x')as file:json.dump(R,file,indent=2,default=str)
if __name__=='__main__':main()
