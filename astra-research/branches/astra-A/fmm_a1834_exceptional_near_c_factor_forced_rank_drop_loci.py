"""At exact9, every C-factor ray must kill a ≥17 projected wedge.
Compute the exact projective forbidden-direction complements block by block."""
from pathlib import Path
import collections as co,itertools as it,time,json
import sympy as sp
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1833_exceptional_near_pencil_wedge_restrictions import get
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import marginal_pivots
def compactAB(F):
 T=tensor([U for U in F if all(U)]);A,B,C=marginal_pivots(T)
 a={i:j for j,i in enumerate(A)};b={i:j for j,i in enumerate(B)}
 X={(a[i],b[j],k):q for (i,j,k),q in T.items()if i in a and j in b}
 return X,len(A),len(B)
def matrix(T,a,b,h,params):
 keep=[j for j in range(4)if j!=h];Q={j:i for i,j in enumerate(keep)}
 idx={u:j for j,u in enumerate(it.combinations(range(3),2))};M=sp.zeros(3*b,3*a)
 def put(i,j,l,c):
    for k in range(3):
       if l!=k:M[idx[tuple(sorted((l,k)))]*b+j,k*a+i]+=c*(1 if l<k else -1)
 for (i,j,k),q in T.items():
    if k==h:
       for l,v in zip(range(3),params):put(i,j,l,-q*v)
    else:put(i,j,Q[k],q)
 return M
def ideal(M,t,r):
 # Evaluate symbolic determinant directly; 9x12 has at most 220 minors.
 L=set()
 for I in it.combinations(range(M.rows),r):
    for J in it.combinations(range(M.cols),r):
       D=M.extract(I,J).det(method='domain-ge')
       if D:
          V=sp.Poly(D,*t,domain=sp.QQ).monic().as_expr()
          if V==1:return ['1'],1
          L.add(V)
 G=sp.groebner(sorted(L,key=str),*t)
 return [str(x)for x in G],len(L)
def main():
 S,_,_,_=frame();E=json.loads(Path('FMM-A1820-triple-anchor-exact-triangle-lift-result.json').read_text());R=[]
 for j in (0,3):
    A=E[j];U,V=get(A,S);P=[];B=[]
    for F in (U,V):
       T,a,b=compactAB(F);assert a in (3,4) and b==3
       K=[];t=sp.symbols('p q r');r=8 if a==3 else 9
       for h in range(4):
          M=matrix(T,a,b,h,t)
          G,k=ideal(M,t,r)
          print(A['exterior'],'a',a,'pivot',h,'minors',k,'ideal',G,flush=True)
          K.append(dict(pivot=h,grobner=G,minors=k))
       P.append(dict(a=a,b=b,locus=K))
    R.append(dict(E=A['exterior'],sectors=P))
 with Path('FMM-A1834-exceptional-near-c-factor-forced-rank-drop-loci-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
