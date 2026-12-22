"""Combine the proposed B-factor saturation with the exact C-factor cone."""
from pathlib import Path
import itertools as it,json,time,collections as co
import sympy as sp
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1833_exceptional_near_pencil_wedge_restrictions import get,transform
from fmm_a1835_exceptional_near_four_way_flattening import normal
from fmm_a1823_affine_near_block_koszul_robustness import arrange,rr
from fmm_a1831_saturated_koszul_image_pairspace import image_constraints
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact
from fmm_a1837_exceptional_near_b_saturation_locus import to_terms
def bound(L,n,cross):
 N=len(L);t=sp.symbols('p:'+str(N));M=sp.Matrix(n,4,[sum(t*j for t,j in zip(t,W))for W in zip(*L)])
 for i in range(n):
    w=sum((M[i,k]*cross[k]for k in range(4)),sp.zeros(2))
    M[i,:]=sp.Matrix([list(w)])
 V=[]
 for i,j in it.combinations(range(n),2):
    for k,l in it.combinations(range(4),2):
       v=sp.expand(M[i,k]*M[j,l]-M[i,l]*M[j,k])
       if v:V.append(v)
 spans=[];stats=[]
 for sector in (0,1):
    if sector==0:
       Q=V+[sp.expand(M[i,0]*M[i,3]-M[i,1]*M[i,2])for i in range(n)]
    else:Q=V+[M[i,j]for i in range(n)for j in (1,2)]
    cases=[]
    for j in range(N):
       d={**dict.fromkeys(t[:j],0),t[j]:1}
       Q0=[q.subs(d)for q in Q];Z=sp.groebner(Q0,*t[j+1:]) if j+1<N else None
       if Z is None:
          if not any(Q0):spans.append(sp.eye(N)[:,j]);cases.append(1)
          else:cases.append(0)
          continue
       if set(Z)=={sp.Integer(1)}:cases.append(0);continue
       LINE=[]
       for q in Z:
          p=sp.Poly(q,*t[j+1:])
          if p.total_degree()!=1:continue
          LINE.append([p.coeff_monomial(t[k])if k>j else (p.coeff_monomial(1)if k==j else 0)for k in range(N)])
       LINE+=[[int(a==b)for a in range(N)]for b in range(j)]
       U=sp.Matrix(LINE).nullspace()if LINE else sp.eye(N).columnspace()
       spans.extend(U);cases.append(len(U))
    stats.append(cases)
 return sp.Matrix.hstack(*spans).rank() if spans else 0,stats
def main():
 t0=time.monotonic();S,_,_,_=frame();E=json.loads(Path('FMM-A1820-triple-anchor-exact-triangle-lift-result.json').read_text())
 R=[]
 for j in (0,3):
    A=E[j];U,V=get(A,S);T,d=compact(tensor([W for W in U+V if all(W)]));Z=to_terms(T,d);cross=normal(T,j==0)
    O=[]
    for b in it.product((0,1,-1),repeat=6):
       if next((x for x in b if x),0)!=1:continue
       if time.monotonic()>t0+100:break
       F=[U for U in transform(Z,b,6,h=1)if all(U)]
       M,d0=arrange(F,1,True);r=rr(M)
       if r!=32:continue
       H=image_constraints(M,d0);L=[list(x)for x in H.nullspace()]
       if len(L)<8:continue
       k,C=bound(L,d0[0],cross)
       print(A['exterior'],b,'L',len(L),'restricted span ≤',k,'all charts',C,flush=True)
       O.append(dict(b=b,span=len(L),allowed_span_at_most=k,charts=C))
       if len(O)>=16:break
    R.append(dict(E=A['exterior'],pilot=O))
 with Path('FMM-A1842-mixed-factor-saturation-small-pilot-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
