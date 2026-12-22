"""One native line omitted: check all affine complements of the seven-crossing packet."""
from fmm_a1881_native_slice_annihilator_screen import *
import random
def tight_hidden(M,Y):
 U=Y.nullspace();assert len(U)==1
 D=sp.Matrix.hstack(*[(U[0].T*Q).T for Q in M])
 V=[sum((x*M0 for x,M0 in zip(q,M)),sp.zeros(3,4))for q in D.nullspace()]
 I=sp.Matrix.hstack(*V).T.rref()[1];assert len(V)==len(I)==2
 return [Q[list(I),:]for Q in V]
def main():
 S,I,_,_=frame();H=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits'];RR=[];rng=random.Random(1893)
 t=sp.symbols('u v w')
 for k in range(3):
  F=[[S[k0]for k0 in J]for J in (H[k],H[k+3])];d0=[len(span(X[j]for U in F for X in U))for j in range(3)];A=[d0.index(k)for k in (8,6,4)]
  L=prep(F,A)
  for num,(W,N,X0,Y) in enumerate(L):
   Z=tight_hidden(L[1-num][0],L[1-num][3])
   V=[p*N[0]+q*N[1] for p,q in ((1,0),(0,1),(1,1),(1,-1))if (p*N[0]+q*N[1]).rank()==1]
   assert len(V)==2
   for l,K in enumerate(V):
    G=[K]
    for A0 in W:
     if sp.Matrix.hstack(*[sp.Matrix(list(q))for q in G+[A0]]).rank()>len(G):G.append(A0)
    G=G[1:];assert len(G)==3
    def M(c):return sp.Matrix.vstack(*[(F*c).T for F in G])
    def P(c):return sp.Matrix.vstack(*[(F*c).T for F in Z])
    C0=K.nullspace();A0=None
    for e in it.product((-1,0,1),repeat=3):
     if next((v for v in e if v),0)!=1:continue
     z=sum((a*b for a,b in zip(e,C0)),sp.zeros(4,1))
     if M(z).det() and P(z).det():A0=z;break
    assert A0 is not None
    MI=M(A0).inv();PI=P(A0).inv()
    def MW(q):return (M(q)+sp.Matrix(t)*(K*q).T)*MI
    Q=[]
    for z in range(25):
     x,y=[sp.Matrix([rng.randrange(-2,3)for j in range(4)])for i in range(2)]
     p,q=P(x)*PI,P(y)*PI
     if not (p*q-q*p).det():continue
     p,q=MW(x),MW(y);U=(p*q-q*p).applyfunc(sp.expand)
     g=sp.expand(U.det())
     if g:Q.append(g)
    B=sp.groebner(Q,*t)
    print(k,num,l,'det polynomials',len(Q),'ideal',list(B),flush=True)
    RR.append(dict(block=k,sector=num,native_ray=l,frozen=[str(x)for x in A0],dets=list(map(str,Q)),ideal=list(map(str,B))))
 with open('FMM-A1893-seven-packet-frozen-pencil-commutators-result.json','x')as file:json.dump(RR,file,indent=2)
if __name__=='__main__':main()
