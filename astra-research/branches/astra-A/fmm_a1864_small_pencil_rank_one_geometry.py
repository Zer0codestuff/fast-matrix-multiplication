"""One-ray quotient of the dimension-four marginal for the bridge family."""
from fmm_a1857_lost_ray_quotient_saturation import *
from fmm_a1823_affine_near_block_koszul_robustness import rr
from fmm_a1240_pole_packet_ranks import marginal_pivots

def Qs():
 S,I,_,_=frame()
 H=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 grp=[[i for j in (d,d+3)for i in H[j]]for d in range(3)]
 P=[pivots(S[i][h]for i in I)for h in range(3)]
 G=[[span(S[i][h]for i in J)for J in grp]for h in range(3)]
 J0=[[12,36,83],[13,37,81],[14,38,82],[15,39,80],[16,40,78],[17,41,79]]
 for J in J0:
  R=[dependencies([residue(S[i][h],P[h])for i in J])[1]for h in range(3)]
  a=next(h for h in range(3)if len(R[h])==2)
  v=S[J[2]][a];Q0=pivots([v]);w=support_of(v,G[a]);k=next(j for j in range(3)if w[j])
  d0=(k,k+3);s=[]
  for j in d0:
   Fs=[[residue(x,Q0)if h==a else x for h,x in enumerate(S[i])]for i in H[j]]
   s.append([X for X in Fs if all(X)])
  C=span(X[a]for U in s for X in U)
  assert len(C)==3
  WW=[]
  for F in s:
   T=tensor(F);M=marginal_pivots(T)
   c0=tuple(j for j in range(3)if j!=a);ba=c0 if len(M[c0[0]])==4 else c0[::-1]
   a0,b0=ba;A=span(X[a0]for X in F);B=span(X[b0]for X in F)
   T=tensor([[coordinate_target(Z,X[j])for j,Z in ((a0,A),(b0,B),(a,C))]for X in F])
   d=(len(A),len(B),3)
   assert d==(4,3,3)
   WW.append([sp.Matrix(3,3,lambda b,c:sp.Rational(T.get((h,b,c),0)))for h in range(4)])
  yield J,WW

def main():
 R=[]
 for J,WW in Qs():
  if J[0]not in (12,15):continue
  O=[]
  for W in WW:
   X=sp.symbols('p q r');I=[]
   for h in range(4):
    Z=iter(X);parameter=[1 if j==h else next(Z)for j in range(4)]
    M=sum((a*B for a,B in zip(parameter,W)),sp.zeros(3,3))
    G=sp.groebner([sp.expand(M.extract(i,j).det())for i,j in it.product(it.combinations(range(3),2),repeat=2)],*X)
    I.append(list(map(str,G)))
   k=[sp.zeros(0,0)]
   print(J,'slices',W,'charts',I,flush=True)
   O.append(dict(charts=I,slices=[[[str(z)for z in R]for R in M.tolist()]for M in W]))
  R.append(dict(E=J,sectors=O))
 with open('FMM-A1864-small-pencil-rank-one-geometry-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
