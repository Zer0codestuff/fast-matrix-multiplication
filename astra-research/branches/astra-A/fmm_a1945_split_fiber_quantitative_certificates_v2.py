"""Certified off-axis normal singular values at all 20 exact core tapes."""
from fmm_a1868_remaining_lost_line_constructive_slices import *
import math
def main():
 S,*_=frame();H=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 D=json.load(open('FMM-A1868-remaining-lost-line-constructive-slices-result.json'));R=[]
 for t in D:
  cut=t['cut'];k=t['old_block']
  F=[[[{i:Q(q)for i,q in V}for V in T]for T in t['terms']]if j==k else [S[i]for i in H[j]+H[j+3]]for j in range(3)]
  G=[];L2=0
  for j,F0 in enumerate(F):
   bases=[span(T[h]for T in F0)for h in range(3)]
   B=[[coordinate_target(bases[h],T[h])for h in range(3)]for T in F0]
   P=[[sp.Matrix([sp.Rational(T[h].get(i,0))for i in range(len(bases[h]))])for h in range(3)]for T in B]
   L2=max(L2,max((z.T*z)[0]for V in P for z in V))
   for pair in [(0,1),(0,2),(1,2)]:
    A=sp.Matrix.hstack(*[sp.kronecker_product(V[pair[0]],V[pair[1]])for V in P])
    Gr=A.T*A
    assert Gr.det()>0
    q=sp.trace(Gr.inv());G.append(dict(block=j,pair=pair,trace_inverse=str(q)))
  K=max(sp.Rational(g['trace_inverse'])for g in G)
  # Certified lower sigma ≥1/m and upper L≤n, avoid square roots.
  m=next(i for i in range(1,1000)if i*i>=K)
  n=next(i for i in range(1,1000)if i*i>=L2)
  e=sp.Rational(1,4*m*n)
  # At Y<e, LY+Y²/(3√3)<1/m, using the rational 1/5 >1/(3√3).
  assert n*e+e**2/5<sp.Rational(1,m)
  assert 2*n*e+e**2 <= sp.Rational(2,3*m)
  assert (n+e)*e+e**2/5 < sp.Rational(1,3*m)
  R.append(dict(target=t['E'],cut=cut,grams=G,L2=str(L2),sigma_lower=str(Q(1,m)),no_cross_radius=str(e)))
  print(t['E'],cut,e,flush=True)
 with open('FMM-A1945-split-fiber-two-radius-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
