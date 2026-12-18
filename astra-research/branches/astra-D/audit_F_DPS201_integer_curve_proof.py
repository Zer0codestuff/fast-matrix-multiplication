"""Rigorous finite exhaustion of the rational curve's integer external products."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
import math,json
from audit_F_DPS201_reparam_local_diagonal import K,u,x,ff,zero,one

def run():
    data=json.load(open('audit_F_DPS201_reparam_exact_result.json'))
    V=[[[ff(t) for t in f] for f in q] for i,q in enumerate(data['recovered_factors']) if i not in data['local_inds']]
    D0=8*u*u+48*u-9;E0=56*u*u-24*u-9
    cases=[(3,(0,4,2),(96*u*u-36*u)/D0),(7,(0,0,2),(24*u*u+18*u)/D0),
           (0,(0,0,0),(48*u*u-18*u)/E0),(0,(0,0,6),(24*u*u-36*u)/E0)]
    for j,ks,h in cases:
        a=K.one
        for k,r in enumerate(ks):a*=V[j][k][r]
        assert a==h
    # For primitive u=a/b, both denominators are integers D,E. The two
    # independent integral combinations force D|36a gcd(3b,4a),
    # and E|18a gcd(3b,4a). Since gcd(D,a),gcd(E,a) divide 9 and
    # gcd(3b,4a) divides 12, absolute D,E <=3888,1944.
    # c=3b−2a then |ac|<=243. For a!=0 this implies |c|<=243,
    # and D=36a^2+12ac−c^2 bounds 36a^2<=3888+2916+243^2;
    # all primitive finite nonzero possibilities have |a|<=42, b<=109.
    raw=[];survivors=[]
    for a,b in product(range(-42,43),range(1,110)):
        if math.gcd(a,b)!=1:continue
        D=8*a*a+48*a*b-9*b*b;E=56*a*a-24*a*b-9*b*b
        if not (D and E):continue
        if abs(D)>3888 or abs(E)>1944:
            if a:continue
        if any(z%q for z,q in ((-108*a*b,D),(144*a*a,D),(54*a*b,E),(72*a*a,E))):continue
        raw.append(str(Q(a,b)))
        zz=K.domain.convert(Q(a,b))
        ok=True;first_fail=None
        for j,U in enumerate(V):
            if not ok:break
            for k0 in product(range(8),repeat=3):
                w=K.one
                for m,k in enumerate(k0):w*=U[m][k]
                n,d=w.numer.evaluate(0,zz),w.denom.evaluate(0,zz)
                if not d or Q(str(n/d)).denominator!=1:
                    ok=False;first_fail=[j,k0,str(n/d) if d else 'pole'];break
        if ok:survivors.append(str(Q(a,b)))
        print(a,b,'integral' if ok else first_fail,flush=True)
    obj=dict(bound_abs_a=42,bound_b=109,nonzero_resultant_style_bound=[3888,1944],four_coefficient_combinations_survivors=raw,
         all_outer_integer_parameters=survivors,infinity='excluded: 72 u^2/E tends to 9/7',
         note='Coefficient-level arithmetic: potential poles in short-factor gauges are canceled before evaluation.')
    Path('audit_F_DPS201_integer_curve_proof_result.json').write_text(json.dumps(obj,indent=2)+'\n')
    print(obj,flush=True)
if __name__=='__main__':run()
