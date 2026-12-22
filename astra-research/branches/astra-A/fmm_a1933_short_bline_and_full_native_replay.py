"""Reproduce B3 exclusion for short rank9, and full left-graph residual."""
from fmm_a1899_five_packet_exceptional_lift import *
def main():
 S,*_=frame();H=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 R=[]
 for k in range(3):
  F=[[S[k0]for k0 in J]for J in (H[k],H[k+3])];d0=[len(span(X[j]for U in F for X in U))for j in range(3)]
  L=prep(F,[d0.index(d)for d in [8,6,4]])
  for j,(M,N,X0,Y)in enumerate(L):
   C=X0.rank();assert C==2
   R.append(dict(core=k,sector=j,C_mod_nativeB=C))
 for J,t,k,g,w,K,W,d in targets():
  if J[0]<100 or tuple(sorted(d))!=(4,5,8):continue
  old=[len(span(S[i][h]for i in g))for h in range(3)];F=make(S,g,w,t['c']);A=[old.index(k)for k in (8,6,4)]
  L=prep(F,A);i=next(i for i,(V,N,X,Y) in enumerate(L)if V[0].rows==2)
  soft=L[i][0];stiff,native,*_=L[1-i]
  x=sp.Symbol('t')
  for u in ([1,x],[0,1]):
   P0=sp.Matrix.hstack(*[(sp.Matrix([u])*V).T for V in soft])
   W0=[sp.factor(P0.extract(p,q).det())for p,q in it.product(it.combinations(range(4),2),repeat=2)]
   assert list(sp.groebner(W0,x))==[1]
  assert len(native)==2
  N=[p*native[0]+q*native[1]for p,q in [(1,0),(0,1),(1,1),(1,-1)]if(p*native[0]+q*native[1]).rank()==1]
  assert len(N)==2 and sp.Matrix.hstack(*N).rank()==2
  U=[]
  for b in N:
   B0=next(b[:,j]for j in range(4)if any(b[:,j]))
   Q=annih(B0)
   V=[Q*A for A in stiff];V=sp.Matrix.hstack(*[sp.Matrix(list(V0))for V0 in V]).columnspace()
   assert len(V)==3
   n,G=r1span([sp.Matrix(2,4,tuple(V0))for V0 in V]);assert n<=2
   U.append(dict(quotient_dimension=3,rankone_span_upper=n,ideals=G))
  R.append(dict(target=J,short_host=k,stiff_quotients=U))
  print(J,k,[x['rankone_span_upper']for x in U])
 with open('FMM-A1933-short-bline-and-full-native-replay-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
