"""Finite dimension replay and soft-side bound at the first viable crossing count."""
from fmm_a1881_native_slice_annihilator_screen import *
from fmm_a1874_crossing_profile_gap_two import bound,partitions
def main():
 P={j:[d for d in it.product(range(1,j),repeat=3)if bound(d)>=j]for j in range(3,8)}
 K=[]
 for p in partitions(10):
  if len(p)<2 or len(p)>3 or any(q not in P for q in p):continue
  C=[d for d in it.product(*(P[j]for j in p))if 10-max(map(sum,zip(*d)))>2]
  if C:K.append((p,C))
 assert [p for p,C in K]==[(3,3,4),(3,7),(4,6),(5,5)]
 assert all(max(D[1])<=5 for p,C in K if p==(3,7)for D in C)
 assert all(max(D[1])<=5 and (max(D[1])<=4 or any(x==2 and y==5 for x,y in zip(*D))) for p,C in K if p==(4,6)for D in C)
 S,I,_,_=frame();H=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 R=[]
 for J,t,k,g,w,K0,W,d in targets():
  if J[0]<100 or tuple(sorted(d))!=(4,5,8):continue
  old=[len(span(S[i][h]for i in g))for h in range(3)];F=make(S,g,w,t['c']);A=[old.index(k)for k in (8,6,4)]
  L=prep(F,A);i=next(i for i,(V,N,X,Y) in enumerate(L)if V[0].rows==2)
  M,N,_,_=L[i];x=sp.Symbol('t')
  D=[]
  for vv in ([1,x],[0,1]):
   P0=sp.Matrix.hstack(*[(sp.Matrix([vv])*V).T for V in M])
   W0=[sp.factor(P0.extract(p,q).det())for p,q in it.product(it.combinations(range(4),2),repeat=2)]
   G=sp.groebner(W0,x);assert list(G)==[1];D.append([str(z)for z in G])
  # Same stiff subsystem as the uncontracted core (coordinate rotations
  # allowed); its full-allowance B kernel closes with C-support exactly four.
  M,N,X,Y=L[1-i]
  n0=Y.nullspace();assert len(n0)==1
  X0=sp.Matrix.hstack(*[(n0[0].T*Q).T for Q in M]);D0=X0.nullspace();assert len(D0)==2
  S0=[sum((q*M0 for q,M0 in zip(d0,M)),sp.zeros(*M[0].shape))for d0 in D0]
  assert sp.Matrix.vstack(*S0).rank()==4
  rays=[p*N[0]+q*N[1]for p,q in ((1,0),(0,1),(1,1),(1,-1))if(p*N[0]+q*N[1]).rank()==1]
  assert len(rays)==2 and sp.Matrix.hstack(*rays).rank()==sp.Matrix.vstack(*rays).rank()==2
  for T in rays:
   cc=next(T[j,:]for j in range(3)if any(T[j,:]))
   NC=annih(cc.T);assert sp.Matrix.vstack(*[NC*M0.T for M0 in M]).rank()==3
  R.append(dict(E=J,cut=t['c'],soft_width_one_slice_upper=2,stiff_fixedB_Csupport=4,stiff_single_native_annihilator=0,grobners=D))
  print(J,t['c'],'soft rank2 in every B slice, stiff forced C4')
 with open('FMM-A1895-ten-crossings-profile-and-soft-side-replay-result.json','x')as file:json.dump(dict(profiles=[dict(ranks=p,count=len(C))for p,C in K],soft=R),file,indent=2)
if __name__=='__main__':main()
