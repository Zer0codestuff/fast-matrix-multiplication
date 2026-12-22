"""Audit 20 constructive projected upper bounds by independent dense pair
matrices, and test protected B differences against whole affected components."""
import sympy as sp,json
from fractions import Fraction as Q
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1857_lost_ray_quotient_saturation import targets
def mat(V):return sp.Matrix(36,len(V),lambda i,j:sp.Rational(V[j].get(i,0)))
def exact(T):
 return {z:sum(A.get(z[0],0)*B.get(z[1],0)*C.get(z[2],0)for A,B,C in T)for z in {(i,j,k)for A,B,C in T for i in A for j in B for k in C}}
def main():
 S,I,_,_=frame();D=[mat([S[i][h]for i in I])for h in range(3)]
 V={(tuple(x['E']),x['cut']):x for x in json.load(open('FMM-A1868-remaining-lost-line-constructive-slices-result.json'))};R=[]
 for J,t,k,g,w,K,W,d in targets():
  if J[0]<100:continue
  a,b,c=[t[z]for z in ('a','b','c')];N=[mat([S[i][h]for i in J])for h in range(3)]
  L=[sp.Matrix.hstack(*F.T.nullspace()).T*N[h]for h,F in enumerate(D)]
  assert [r.rank()for r in [L[a],L[b],L[c]]]==[2,1,2]
  assert all(any(L[b][:,j])for j in range(3))
  v=L[c].nullspace()[0];j,l=[k for k in range(3)if v[k]]
  q=sp.Rational(L[b][:,j].dot(L[b][:,l]))/L[b][:,j].dot(L[b][:,j])
  assert q and L[b][:,l]==q*L[b][:,j]
  Delta=N[b][:,l]-q*N[b][:,j]
  Wb=mat([S[i][b]for i in g])
  assert Wb.row_join(Delta).rank()==Wb.rank()+1
  assert D[b].row_join(Delta).rank()==D[b].rank()
  # Decode the projected nine extensional rank-one products and independently
  # evaluate them in physical coordinates. Original quotient recomputation
  # uses an explicit linear row transform with a single cleared coordinate.
  z0=V[tuple(J),c];U=[[{i:Q(v)for i,v in Z}for Z in Y]for Y in z0['terms']]
  assert len(U)==9 and all(all(F)for F in U)
  W0=N[c]*v
  s=next(j for j in range(36)if W0[j])
  def proj(F):
   z=F.get(s,0)/Q(str(W0[s]))
   return {i:v for i in range(36)if (v:=F.get(i,0)-z*Q(str(W0[i])))}
  B=[[proj(X)if h==c else X for h,X in enumerate(S[i])]for i in g]
  C=[[proj(X)if h==c else X for h,X in enumerate(Y)]for Y in U]
  U0=exact(B);U1=exact(C);assert {K:z for K,z in U0.items()if z}=={K:z for K,z in U1.items()if z}
  R.append(dict(E=J,axes=[a,b,c],block=k,upper=9,relation_support=[j,l],B_scale=str(q),affected_Brank=Wb.rank(),affected_Brank_plus_difference=Wb.row_join(Delta).rank(),expansion_entries=len(set(U0)|set(U1))))
  print(J,c,'nine products exact, protected difference outside affected component',flush=True)
 with open('FMM-A1869-remaining-lost-line-paired-lift-barrier-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
