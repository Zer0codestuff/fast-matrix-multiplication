"""Replay exact endpoints for six lost-ray cores; independent absolute
minors, physical rank selectors, explicit four-way and projected Koszul ranks."""
from fmm_a1858_native_lost_ray_quadric_loci import *
from fmm_a1833_exceptional_near_pencil_wedge_restrictions import transform

def matrix0(V):
 return sp.Matrix(36,len(V),lambda i,j:sp.Rational(V[j].get(i,0)))
def encoded(V):return [[str(u)for u in r]for r in V.tolist()]
def direct_replay(W,j):
 v=[1,1,0,0] if j==0 else [1,1,-1,1]
 U=[F for F in transform(W,v,4) if all(F)]
 y,d=arrange(U,2)
 assert d==(3,7,6) and rr(y)==16
 CT=tensor(W);A,B,C,D=[sp.Matrix(7,6,lambda a,b:sp.Rational(CT.get((a,b,c),0)))for c in range(4)]
 V=A.row_join(C).col_join(D.row_join(B-D))
 assert V.rank()==11
 return dict(off=v,projected_wedge=rr(y),fourway=V.rank(),fourway_matrix=encoded(V))

def main():
 S,I,_,_=frame()
 Old=[matrix0([S[i][h]for i in I])for h in range(3)]
 R=[]
 UU=[x for x in targets()if x[0][0]<100];TT=list(trial())
 bas=[compact(tensor(TT[x][1]))[0]for x in (0,3)]
 for idx,((J,t,k,g,w,K,W,d),(_,T,P)) in enumerate(zip(UU,TT)):
  a,b,c=[t[z]for z in ('a','b','c')]
  N=[matrix0([S[i][h]for i in J])for h in range(3)]
  L=[sp.Matrix.hstack(*M.T.nullspace()).T*N[h] for h,M in enumerate(Old)]
  aa=L[a];assert aa.rank()==2
  f=aa.nullspace();assert len(f)==1
  assert any(N[a]*f[0]) and any(L[b])
  H=sp.Matrix.hstack(*[sp.kronecker_product(L[b][:,i],N[c][:,i])for i in range(3)])
  assert H.col_join(f[0].T).rank()==H.rank()
  assert L[c].rank()==2
  y=N[c]*L[c].nullspace()[0];assert any(y) and sp.Matrix.hstack(y,matrix0([w])).rank()==1
  assert Old[c].row_join(matrix0([w])).rank()==18
  axis=[d.index(s)for s in(7,6,4)]
  assert len(T)==10
  WW,ds=compact(tensor(T));assert ds==(7,6,4)
  rep=idx//3;I0=iso(WW,bas[rep],ds);assert I0
  perm=I0['permutations'];sig=I0['signs']
  assert {tuple(perm[h][p[h]]for h in range(3)):z*sig[0][perm[0][p[0]]]*sig[1][perm[1][p[1]]]*sig[2][perm[2][p[2]]] for p,z in WW.items()}==bas[rep]
  record=dict(E=J,axes=[a,b,c],block=k,mode_order=axis,native_count=len(T),left_relation=list(map(str,f[0])),rowspan_rank=H.rank(),C_intersection=encoded(y),isomorphism=I0)
  if idx in (0,3):
   assert sum(p[1]for p in P)==7 and [p[2]for p in P]==[3,3]
   assert len(pivots(F[0]for F in T[:5]))+len(pivots(F[0]for F in T[5:]))==7
   assert len(pivots(F[1]for F in T[:5]))+len(pivots(F[1]for F in T[5:]))==6
   record.update(direct_replay(T,rep))
   off=record['off'];out=[]
   for X,A,B in P:
    L=[]
    for h in range(4):
     t0=sp.symbols('p q r');s=sp.Symbol('s');z=iter(t0)
     u,v,x,y=[1 if j==h else next(z) for j in range(4)]
     Q=u*(v-y)-x*y
     M=matrix(X,A,B,h,t0);rankcut=8 if A==3 else 9
     # Direct row/column minor enumeration, independent of the Schur elimination.
     G,n=ideal(M,t0,rankcut)
     F=sp.groebner([*[sp.sympify(vv)for vv in G],s*Q-1],s,*t0)
     if A==3:
      assert list(F)==[1]
     else:
      eq=(x,y) if rep==0 else (x+u,y-v)
      for e in eq:
       E=next((k for k in range(1,9) if F.reduce(sp.sympify(e)**k)[1]==0),None)
       assert E,(J,A,h,e,list(F))
     L.append(dict(pivot=h,n=n,off_chart=list(map(str,F))))
    out.append(dict(first_axis=A,charts=L))
   record['loci']=out
  R.append(record)
  print(J,'verified charge 2+1, 1D intersection, quadric-secant quotient representative',rep,flush=True)
 with open('FMM-A1859-native-quadric-secant-exact-certificate-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
