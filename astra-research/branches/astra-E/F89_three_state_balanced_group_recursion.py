"""Exact three-state pressure polynomial for safe adaptive mixed-leg pairs."""
from collections import Counter
from fractions import Fraction
from decimal import Decimal,localcontext
from itertools import combinations
from pathlib import Path
import math,json,sys
from F84_multileg_convex_group_atlas import choose,bits
p=Path(__file__).parent

def run(n):
 J=json.loads((p/f'F88-LITA-{n}-EXACT-COMMON-FACTOR-RESTRICTIONS.json').read_text());R=J['actual_base'];assert n&(n-1)==0;ell=n.bit_length()-1
 key={(g['mode'],sum(1<<j for j in g['ids']))for g in J['all_nonsingleton_projective_classes']if len(g['ids'])==2};key=sorted(key)
 _,A0,heurA,sA,cA=choose([(v,m)for m,v in key],.9)
 menu=[]
 for b in combinations(range(3),2):
    z=[(v,m)for m,v in key if m in b];_,B0,heurB,sB,cB=choose(z,.9);menu.append((len(B0),B0,heurB,b))
 _,B,heurB,allowed=max(menu,key=lambda r:r[0]);L=[[(m,v) for m,v in key if m==i] for i in range(3)];C=max(L,key=len);A=A0
 H=[list(map(lambda w:(w[0],list(bits(w[1]))),Z)) for Z in (A,B,C)]
 C0=[len(x)for x in H];assert C0[0]>=C0[1]>C0[2]>0; nA,nB,nC=C0
 assert all(len(set(j for _,I in U for j in I))==2*len(U)for U in H)
 assert len({m for m,I in H[1]})<=2 and len({m for m,I in H[2]})<=1
 D=[R-2*g for g in C0];prod=math.prod(C0);power=3*ell
 base=10**30
 def val(x):
    top=x**power;bot=base**power
    if top<=max(D)*bot:return -1
    return math.prod(top-d*bot for d in D)-prod*x**3*base**(3*power-3)
 lo,hi=base,2*base
 while hi-lo>1:
    mid=(hi+lo)//2
    if val(mid)>0:hi=mid
    else:lo=mid
 assert val(lo)<=0<val(hi)
 with localcontext() as ctx:
    ctx.prec=35;ap=3*(Decimal(lo+hi)/Decimal(2*base)).ln()/Decimal(2).ln();apS=min(q['pressure_root_3t']for q in J['single_mode'])
 out=dict(shape=J['shape'],rank=R,source=J['source'],source_sha=J['rawsha'],counts=C0,single_counts=D,exact_pressure_polynomial=f'({"*".join(f"(x^{power}-{a})" for a in D)})-{prod}*x^3',positive_root_certified_bracket=[f'{lo}/{base}',f'{hi}/{base}'],direct_exponent_approx=str(ap),strict_improvement_from_single_mode=apS-float(ap),previous_local_power=J['pure_square_exponent'],heuristic_components=[heurA,heurB,0],matchings=H,charts=['balanced (0,0,0): all legs; pairs lead to state1','one large (0,0,1): both shorter axes; pairs lead to state2','one short (0,1,1): only shorter axis; pairs lead back to state0'])
 (p/f'F89-{n}-THREE-STATE-BOUND-EXACT-CERTIFICATE.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v for k,v in out.items()if k!='matchings'},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
