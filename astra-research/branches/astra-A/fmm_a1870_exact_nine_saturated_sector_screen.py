"""Find rigorous rank-nine lower tests for the twenty contracted cores."""
import sympy as sp,itertools as it,json
from fmm_a1857_lost_ray_quotient_saturation import *
from fmm_a1823_affine_near_block_koszul_robustness import arrange,rr
from fmm_a1831_saturated_koszul_image_pairspace import image_constraints
from fmm_a1240_pole_packet_ranks import marginal_pivots

def make(S,g,w,c):
 Q0=pivots([w]);F=[[residue(x,Q0)if j==c else x for j,x in enumerate(S[i])]for i in g]
 return [[X for X in U if all(X)]for U in (F[:5],F[5:])]
def main():
 S,I,_,_=frame();R=[]
 V={(tuple(x['E']),x['cut']):x for x in json.load(open('FMM-A1868-remaining-lost-line-constructive-slices-result.json'))}
 for J,t,k,g,w,K,W,d in targets():
  if J[0]<100:continue
  c=t['c'];F=make(S,g,w,c)
  old=[len(span(S[i][h]for i in g))for h in range(3)]
  h=old.index(4);a=old.index(8);b=old.index(6);assert len(F)==2
  sec=next(i for i,VV in enumerate(V[tuple(J),c]['sectors'])if VV['upper']==5)
  C=span(X[h]for U in F for X in U);GG=[]
  for U in F:
   A=span(X[a]for X in U);B=span(X[b]for X in U)
   GG.append([[coordinate_target(Z,X[j])for j,Z in ((a,A),(b,B),(h,C))]for X in U])
  V0=GG[sec];M,ds=arrange(V0,2);H=image_constraints(M,ds)
  dim=ds[0]*ds[2]-rr(H)
  YY=tensor(V0);X=[sp.Matrix(ds[2],ds[0],lambda u,v:sp.Rational(YY.get((j,u,v),0)))for j in range(ds[1])]
  proj=sp.Matrix.hstack(*[sp.Matrix(list(V))for V in X]);n=proj.rank()
  assert not any(H*proj)
  rows=[];x=sp.symbols('p q r')
  for j in range(ds[1]):
   u=iter(x);z=[1 if k==j else next(u)for k in range(ds[1])]
   P=sum((v*Q0 for v,Q0 in zip(z,X)),sp.zeros(ds[2],ds[0]))
   G=sp.groebner([P.extract(I,J).det()for I,J in it.product(it.combinations(range(ds[2]),2),it.combinations(range(ds[0]),2))],*x)
   rows.append(list(map(str,G)))
  print(J,'cut',c,'soft',1-sec,'stiff',ds,'allow',dim,'core native',n,'charts',rows[:1],flush=True)
  R.append(dict(E=J,c=c,axes=[a,b,h],core=d,stiff=ds,allow=dim,stiff_slice_rank=n,loci=rows))
 with open('FMM-A1870-exact-nine-saturated-sector-screen-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
