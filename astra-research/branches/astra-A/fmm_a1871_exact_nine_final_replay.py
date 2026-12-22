"""Exact checked saturations/rank-nine classification for all final quotients."""
from fmm_a1870_exact_nine_saturated_sector_screen import *
def main():
 S,I,_,_=frame()
 V={(tuple(x['E']),x['c']):x for x in json.load(open('FMM-A1870-exact-nine-saturated-sector-screen-result.json'))}
 M={(tuple(x['E']),x['cut']):x for x in json.load(open('FMM-A1868-remaining-lost-line-constructive-slices-result.json'))}
 R=[]
 for J,t,k,g,w,K,W,d in targets():
  if J[0]<100:continue
  cut=t['c'];z=V[tuple(J),cut]
  a,b,h=z['axes'];x=sp.symbols('p q r');R0=[]
  for j,gg in enumerate(z['loci']):
   G=sp.groebner(list(map(sp.sympify,gg)),*x);g0=iter(x)
   P=[sp.Poly(G.reduce(sp.Integer(1)if j==k else next(g0))[1],*x)for k in range(4)]
   U=set(z for q in P for z,v in q.terms());R0.extend([[q.coeff_monomial(z)for q in P]for z in U])
  L=sp.Matrix(R0).nullspace()
  assert L and any(any(v)for v in L)
  F=make(S,g,w,cut);C=span(T[h]for U in F for T in U)
  V0=[]
  for U in F:
   A=span(T[a]for T in U);B=span(T[b]for T in U)
   Y=[[coordinate_target(Q0,T[j])for j,Q0 in ((a,A),(b,B),(h,C))]for T in U]
   P0={U:i for i,U in enumerate(it.combinations(range(len(C)),2))};X=sp.zeros(len(P0)*len(B),len(C)*len(A))
   for (u,v,z0),q in tensor(Y).items():
    for r in range(len(C)):
     if r!=z0:X[P0[tuple(sorted((r,z0)))]*len(B)+v,r*len(A)+u]+=q*(1 if z0<r else -1)
   V0.append(rr(X))
  if d[a]==8:
   mode='saturated ordinary flattening'
  else:
   assert len(C)==4 and sum(V0)==24
   assert z['allow']==z['stiff_slice_rank']==4
   mode='saturated Koszul image'
  assert M[tuple(J),cut]['upper']==9
  print(J,cut,mode,'sector wedges',V0,flush=True)
  R.append(dict(E=J,c=cut,rank=9,proof=mode,stiff_rank_one_hyperplane=[[str(x)for x in q]for q in L],wedges=V0))
 with open('FMM-A1871-exact-nine-final-replay-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
