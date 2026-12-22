"""Finite projective line restriction tests certifying squarefree leading octics."""
import sympy as sp,json,random
from pathlib import Path
from math import gcd
P,Q,R=sp.symbols('p q r');z,x=sp.symbols('z x')
def main():
 D=json.loads(Path('FMM-A1584-pole-leading-local-exceptional-line-result.json').read_text())
 rr=random.Random(741019);out={}
 for a,S in D.items():
   out[a]=[]
   for d in S:
      FF=[sp.sympify(s['poly'])for s in d['factors']]
      gg=None;checks=[]
      for j in range(10):
        u,v=[[rr.randint(-2,2)for _ in range(3)]for _ in range(2)]
        if sp.Matrix(u).cross(sp.Matrix(v)).is_zero_matrix:continue
        F=sp.Poly(sp.prod(f.subs({w:y*x+t for w,y,t in zip((P,Q,R),u,v)},simultaneous=True)for f in FF),x)
        if F.degree()!=8:continue
        p=sp.Poly(sp.discriminant(F.as_expr(),x)*F.LC(),z,domain=sp.QQ)
        if not p:continue
        p=p.monic()
        checks.append(dict(reference=u,offset=v,discriminant_times_lead=str(p.as_expr())))
        gg=p if gg is None else gg.gcd(p)
        if gg.degree()==0:break
      assert gg is not None
      print(a,d['held'],'gcd',gg.as_expr(),flush=True)
      out[a].append(dict(axis=d['held'],samples=checks,gcd_polynomial=str(gg.as_expr())))
 with Path('FMM-A1587-pole-line-squarefree-cover-result.json').open('x')as file:json.dump(out,file)
if __name__=='__main__':main()
