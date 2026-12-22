"""Exact small normal forms and rank-one loci for the 7×6×4 boundary quotient."""
from pathlib import Path
from fractions import Fraction as Q
import collections as co,itertools as it,time,json
import sympy as sp
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1789_binary_paired_quotient_planes import cfg
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
def minors(A,k):
 M=set()
 for I in it.combinations(range(A.rows),k):
    for J in it.combinations(range(A.cols),k):
       z=A.extract(I,J).det()
       if not z:continue
       p=sp.Poly(z,*sorted(A.free_symbols,key=str))
       if p.as_expr():M.add(p.monic().as_expr())
 return list(M)
def main():
 S,_,_,_=frame();E=json.loads(Path('FMM-A1788-independent-six-two-anchor-checks-result.json').read_text())['forms']
 W=json.loads(Path('FMM-A1780-six-minimal-interface-targets-result.json').read_text())
 R=[]
 for j in (0,3):
    z=E[j];p=W[j];I=[i for i in p['full_I']if i not in z['I']]
    a={i:Q(q)for i,q in enumerate(z['within_a'])if Q(q)}
    K,M,b,c,n,m=cfg(S,I,z['axis'],a,*z['ordered']);x=sp.symbols('p q r s t u v')
    A=sp.Matrix(n,m,[sum(q*V.get(i,0)for q,V in zip(x,pivots(K).values()))for i in range(n*m)])
    out={}
    print(z['I'],A,flush=True)
    for k in (2,3):
       # Ignore identical zero fibers; affine charts based on first nonzero parameter.
       U=minors(A,k);G=[]
       for i,t in enumerate(x):
          R0=sp.groebner([f.subs(dict(zip(x[:i+1],[0]*i+[1])))for f in U],*x[i+1:]) if i<len(x)-1 else None
          if R0 is not None:out0=(bool(R0.is_zero_dimensional),[str(f)for f in list(R0)])
          else:out0=(True,['1']if any(sp.expand(f.subs(dict(zip(x,[0]*(len(x)-1)+[1]))))for f in U)else [])
          print('minor',k,'chart',t,out0,flush=True);G.append(out0)
       out[k]=G
    R.append(dict(I=z['I'],normal_form=[[str(v)for v in U]for U in A.tolist()],loci=out))
 with Path('FMM-A1793-symbolic-coupled-block-rank-loci-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
