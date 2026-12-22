"""Find quadratic obstructions to a full-span affine clique of rank-two differences."""
from pathlib import Path
import itertools as it,json,time
import sympy as sp

def main():
 H=json.loads(Path('FMM-A1405-physical-core-rank-two-cap-diagnostic-result.json').read_text())[-1]
 x=sp.symbols('x:10');V=list(map(sp.sympify,H['eq']));out=[x[i]for i in [2,3,4,5]];bulk=[a for a in x if a not in out]
 t=time.monotonic();G=sp.groebner(V,*bulk,*out,domain=sp.QQ,order='lex')
 Q=[v for v in G.exprs if v.free_symbols<=set(out)]
 print('elimination',round(time.monotonic()-t,2),'size',len(G.exprs),'projected',Q,flush=True)
 with Path('FMM-A1408-physical-core-rank2-quotient-quadratic-result.json').open('x')as file:json.dump(dict(generators=list(map(str,Q)),full_size=len(G.exprs)),file)
if __name__=='__main__':main()
