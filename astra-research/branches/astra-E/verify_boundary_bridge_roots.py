"""Verify the specialized rank-five witnesses have no exceptions in m>=7."""
import json
from sympy import Poly,QQ,symbols,sympify
from five_cut_symbolic import K
from pathlib import Path
HERE=Path(__file__).resolve().parent
R=json.load(open(HERE/'boundary-bridge-flattening-scout.json'));m=symbols('m');rows=[]
for r in R:
 if not r['full_rank_five_flattening_to_A']:
  assert r['vertex']==2 and r['factor_span_ranks'][0]==4 and r['paired_span_rank']==5
 cs=[c for _,c in r['factor_pivots'][0]+r['pair_pivots']];out=set();inpot=set()
 for c in cs:
  q=K.from_expr(sympify(c));assert q
  for v in (q.numer,q.denom):
   p=Poly(v.as_expr(),m,domain=QQ).monic();out.add(p);inpot.update(k for k in p.ground_roots() if k.q==1 and k>=7)
 rec=dict(vertex=r['vertex'],certificate=f'rank {r["factor_span_ranks"][0]} in first flattening',exceptions=[str(k) for k in sorted(inpot)],polynomials=sorted(str(p.as_expr()) for p in out));rows.append(rec)
assert {r['vertex'] for r in rows}==set(range(7))
assert not any(r['exceptions'] for r in rows)
(HERE/'boundary-bridge-flattening-roots.json').write_text(json.dumps(rows,indent=2));print('six rank-five cases and one rank-four case; no integer exceptions m>=7')
