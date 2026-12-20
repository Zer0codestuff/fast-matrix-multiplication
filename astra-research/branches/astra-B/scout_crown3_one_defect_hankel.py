"""Look for a single Hankel defect of the weighted crown pair pencil."""
from sympy import symbols,Matrix,factor,groebner,QQ
from pathlib import Path
import json
from audit_crown3_centered_field_hankel import p,b,c,d,z,B,P,T,E,G,prod
def run():
    U=Matrix([[E[i],E[3+i]]for i in range(3)])
    F=[factor(U.extract([i,j],[0,1]).det())for i,j in ((0,1),(0,2),(1,2))]
    print('minors',list(map(str,F)),flush=True)
    print('c=0',list(map(str,[factor(x.subs(c,0))for x in F])),flush=True)
    W=groebner([*F,z*T-1],z,c,d,b,domain=QQ.frac_field(p))
    print('basis',[str(factor(x.as_expr()))for x in W.polys],flush=True)
    J=dict(minors=list(map(str,F)),c0_minors=list(map(str,[factor(x.subs(c,0))for x in F])),basis=[str(factor(x.as_expr()))for x in W.polys])
    Path('B-E35-CROWN3-CENTERED-FIELD-ONE-HANKEL-DEFECT.json').write_text(json.dumps(J,indent=2)+'\n')
if __name__=='__main__':run()
