"""Determine projective allowed C-factor lines of the new one-lost-ray targets."""
from fmm_a1857_lost_ray_quotient_saturation import *
from fmm_a1834_exceptional_near_c_factor_forced_rank_drop_loci import compactAB,matrix,ideal

def trial():
 R=[]
 for J,t,k,g,w,K,W,d in targets():
  if J[0]>=100:break
  a=[d.index(s)for s in(7,6,4)]
  T=[[F[h]for h in a]for F in K];assert len(T)==10
  P=[]
  for I in (T[:5],T[5:]):
    X,A,B=compactAB(I)
    assert A in (3,4) and B==3,(A,B)
    P.append((X,A,B))
  yield J,T,sorted(P,key=lambda u:u[1])

def residual(M):
 A=M.as_mutable();s=0
 while s<min(A.shape):
  k=next(((i,j)for i in range(s,A.rows)for j in range(s,A.cols)if A[i,j].is_number and A[i,j]),None)
  if k is None:break
  i,j=k;A.row_swap(s,i);A.col_swap(s,j)
  p=A[s,s]
  for i0 in range(s+1,A.rows):
    q=A[i0,s]/p
    if not q:continue
    for j0 in range(s+1,A.cols):A[i0,j0]=sp.expand(A[i0,j0]-q*A[s,j0])
  s+=1
 return s,A[s:,s:]

def main():
 R=[]
 for i,(J,T,P) in enumerate(trial()):
  if i not in (0,3):continue
  O=[]
  for X,A,B in P:
   L=[];t=sp.symbols('p q r');r=8 if A==3 else 9
   for h in range(4):
    M=matrix(X,A,B,h,t)
    s,N=residual(M)
    G,k=(['1'],1) if s>=r else ideal(N,t,r-s)
    L.append(dict(pivot=h,grobner=G,minors=k,constant_pivots=s))
    print(J,A,h,'const',s,'ideal',G,flush=True)
   O.append(dict(a=A,b=B,locus=L))
  R.append(dict(E=J,sectors=O,C_terms=[[{i:str(q)for i,q in F[2].items()} for F in T]]))
 with open('FMM-A1858-native-lost-ray-quadric-loci-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
