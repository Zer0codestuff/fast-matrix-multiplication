"""Interval proof of the best unregulated pressure among the uniform P4 even family, not a rank lower bound."""
from flint import arb, fmpq,ctx
from pathlib import Path
import json
p=Path(__file__).parent
ctx.prec=220
lo=fmpq(27550343536,10**10);hi=fmpq(27550343538,10**10)
def val(n,w):
 d=n//2;R=(n**3+9*n*n+17*n+12)//3;g=3*(d*d-d-1);q=arb(w)
 return R-4*g+2*g*arb(2)**(q/3)-arb(n)**q
assert val(30,lo)>0 and val(30,hi)<0
D=[]
for n in range(8,90,2):
 if n==30:continue
 Z=val(n,hi);assert Z>0,(n,Z);D.append(dict(n=n,power_bracket_positive_lower=str(Z.lower().fmpq())))
G=arb(90)**(3-arb(hi))-3;assert G>0
print('uniform pressure optimum n30 bracket',lo,hi,'other finite',len(D),'tail certificate',G,flush=True)
(p/'F93-GLOBAL-EVEN-P4-PRESSURE-SCOPE-INTERVAL-CERTIFICATE.json').write_text(json.dumps(dict(bounds=[str(lo),str(hi)],N=30,excluded_even_candidates=D,excluded_tail_N=90,tail_proven_positive_lower=str(G.lower().fmpq()),scope='always-full projective P4 pairs in the exact even LITA chart only, not a computational-complexity or matrix-rank lower bound'),indent=2)+'\n')
