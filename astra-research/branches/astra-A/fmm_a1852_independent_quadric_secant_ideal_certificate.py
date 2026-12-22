"""Verify the projective union of allowed factor rays via exact localization."""
from pathlib import Path
import itertools as it,json
import sympy as sp
def main():
 E=json.loads(Path('FMM-A1834-exceptional-near-c-factor-forced-rank-drop-loci-result.json').read_text())
 p,q,r,w=sp.symbols('p q r w');R=[]
 for j,A in enumerate(E):
    B=[]
    for S in A['sectors']:
       D=[]
       for T in S['locus']:
          h=T['pivot'];Z=iter((p,q,r));K=[1 if k==h else next(Z)for k in range(4)]
          Q=sp.expand(K[0]*(K[1]+K[3])-K[2]*K[3])
          V=[sp.sympify(v)for v in T['grobner']]
          if S['a']==3:
             G=sp.groebner(V,p,q,r);assert G.reduce(Q**3)[1]==0
             D.append(dict(pivot=h,cube_of_quadric_in_ideal=True))
          else:
             L=[K[0]-K[2],K[1]+K[3]]if j==0 else [K[2],K[3]]
             G=sp.groebner([*V,w*Q-1],w,p,q,r)
             for l in L:
                if G.reduce(sp.sympify(l))[1]!=0:
                   U=sp.groebner([*V,w*Q-1,sp.Symbol('t')*l-1],sp.Symbol('t'),w,p,q,r)
                   assert list(U)==[1]
             D.append(dict(pivot=h,off_quadric_implies_secant=True,loc=[str(x)for x in G]))
       B.append(dict(a=S['a'],checks=D))
    print(A['E'],'all 8 projective patches checked',flush=True)
    R.append(dict(E=A['E'],sectors=B))
 with Path('FMM-A1852-independent-quadric-secant-ideal-certificate-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
