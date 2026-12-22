"""Combine exact minor gcd containment with genuine rebased regular points on every legal factor."""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from sympy import symbols,Poly,QQ
import json
p=Path(__file__).parent
P=p/'verify_F512_same_parity_pairspan_divisor_scan.json';A=P.read_bytes()
assert sha256(A).hexdigest()=='32d7bc03ebc7bde2ea06f4b2739250b75b2af379b7ee51b3e51ecbf7b4f52837'
P=p/'scout_F513_exact_legal_divisor_recompression.json';B=P.read_bytes()
S=json.loads(B);V=symbols('x0 y0 x1 y1 x2 y2')
E={str(v)for v in V}|{str(v)+' - 1'for v in V}
C=[]
for a in json.loads(A):
 out=[]
 for f,k in a['gcd_factors']:
  if f in E:continue
  t=Poly(f.replace('^','**'),*V,domain=QQ)
  w=next(u for u in S if isinstance(u['test'][0],dict) and u['test'][0]['same_parity_join'][a['axis']][a['paired_strips'][0]]==4
   and not t.eval(dict(zip(V,map(Q,u['t'])))))
  out.append((f,k,w['label'],w['t']))
 C.append(dict(axis=a['axis'],paired_strips=a['paired_strips'],legal_factors_rebased=out))
print('exact rebasing input',sha256(B).hexdigest(),'all lit candidates',len(S))
for c in C:print(c['axis'],c['paired_strips'],len(c['legal_factors_rebased']))
O=p/'verify_F518_no_legal_divisor_same_parity_loss.json'
O.write_text(json.dumps(C,indent=2)+'\n');print(sha256(O.read_bytes()).hexdigest())
