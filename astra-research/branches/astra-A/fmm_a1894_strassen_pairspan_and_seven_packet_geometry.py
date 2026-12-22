"""Exact Strassen pairspan purity and all twelve seven-packet boundary corners."""
from fmm_a1884_hidden_mm2_exact_154_seeds import *
from fmm_a1893_seven_packet_frozen_pencil_commutators import tight_hidden
def encode(A):return [[str(q)for q in row]for row in A.tolist()]
def main():
 ST=strassen();R=[]
 for a,b in it.combinations(range(3),2):
  V=[sp.Matrix(F[a])*sp.Matrix(F[b]).T for F in ST]
  assert sp.Matrix.hstack(*[sp.Matrix(list(W))for W in V]).rank()==7
  C=[]
  for h in range(7):
   s=sp.symbols('p:6');I=iter(s)
   X=sum(((1 if i==h else next(I))*W for i,W in enumerate(V)),sp.zeros(4,4))
   E=[X.extract(I,J).det()for I in it.combinations(range(4),2)for J in it.combinations(range(4),2)]
   G=sp.groebner(E,*s)
   assert all(G.reduce(z)[1]==0 for z in s)
   C.append(list(map(str,G)))
  R.append(dict(pair=[a,b],projective_ideals=C))
  print('Strassen pair',a,b,'exactly seven projective rank-one points')
 S,I,_,_=frame();H=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 for k in range(3):
  F=[[S[k0]for k0 in J]for J in (H[k],H[k+3])];d0=[len(span(X[j]for U in F for X in U))for j in range(3)];A=[d0.index(k)for k in (8,6,4)]
  L=prep(F,A);O=[]
  for s,(W,N,X0,Y) in enumerate(L):
   L0=[p*N[0]+q*N[1]for p,q in [(1,0),(0,1),(1,1),(1,-1)]if(p*N[0]+q*N[1]).rank()==1]
   assert len(L0)==2
   assert sp.Matrix.hstack(*L0).rank()==sp.Matrix.vstack(*L0).rank()==2
   V=Y.nullspace();assert len(V)==1
   Q0=sp.Matrix.hstack(*[(V[0].T*W0).T for W0 in W]);U=Q0.nullspace();assert len(U)==2
   Z0=[sum((x*M0 for x,M0 in zip(q,W)),sp.zeros(3,4))for q in U]
   # W = Z + the two native lines, and the rank-tight B plane supports just Z.
   assert sp.Matrix.hstack(*[sp.Matrix(list(Z))for Z in L0+Z0]).rank()==4
   for j,K in enumerate(L0):
    c=next(K[i,:]for i in range(3)if any(K[i,:]))
    NC=annih(c.T);Y1=sp.Matrix.vstack(*[NC*M.T for M in W])
    assert Y1.rank()==3
    K1=L0[1-j]
    B0=sp.Matrix.hstack(*V[0].T.nullspace(),next(K[:,i]for i in range(4)if any(K[:,i])))
    assert B0.det()
    B= B0.inv()
    C0=B*K;C1=B*K1
    assert C0[:2,:]==sp.zeros(2,4)
    d=C1[2,:]
    assert sp.Matrix.vstack(C0[2,:],d).rank()==2
    assert any(C1[:2,:]) and C1[:2,:].rank()==1
    O.append(dict(sector=s,native_line=j,complementB=encode(B),corner_C_directions=encode(sp.Matrix.vstack(C0[2,:],d))))
  R.append(dict(block=k,native_lines=O))
  print('block',k,'all four affine corner charts verified')
 with open('FMM-A1894-strassen-pairspan-and-seven-packet-geometry-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
