"""Audit support of exact pair minors and classify finite/p∞ poles projectively."""
from pathlib import Path
from fractions import Fraction as F
import json
from audit_DPS48_curve_pair_minors import projector,prim
from scout_DPS48_mixed_intertwiner import load
from replay_DPS48_fixed_leg_linear_lead import fq
from flint import fmpq,fmpq_poly
from itertools import product

def order(g,z):
    if not g:return 10**9
    if z is None:return -g.degree()
    p=fmpq_poly([-z,1]);k=0
    while not g(z):
        g,r=divmod(g,p);assert not r;k+=1
    return k
def valuation(F0,z):
    return min(order(fq(a),z)-order(fq(b),z)for a,b in F0 if a)
def comb(W,z):return [sum(valuation(R,z)for R in T)for T in W]

def main():
    H=json.loads(Path('DPS48-CURVE-PAIR-MINORS.json').read_bytes());O=[]
    for (name,W),D in zip([projector(),*load()],H,strict=True):
        assert tuple(D['curve'])[:2]==tuple(name)[:2]
        V=dict(curve=name,modes=[])
        for J in D['modes']:
            P=[fq(S['determinant'])for S in J['minors']];r=P[0]
            for p in P[1:]:r=r.gcd(p)
            h=fq(J['gcd'])
            assert h.degree()==r.degree() and not divmod(r,h)[1]
            assert not J['candidate_high']
            Q=fmpq_poly([1]);T=[]
            for z,m in J['candidate_linear']:
                z=fmpq(z);Q*=fmpq_poly([-z,1])**m
                c=comb(W,z)
                assert min(c)<0
                T.append(dict(t=str(z),fixed_projective_poles=[i for i,v in enumerate(c)if v<0],orders=[v for v in c if v<0]))
            assert Q.degree()==h.degree() and not divmod(h,Q)[1]
            if not T:assert h.degree()==0
            c=comb(W,None)
            V['modes'].append(dict(modes=J['modes'],finite=T,at_infinity=dict(poles=[i for i,v in enumerate(c)if v<0],orders=[v for v in c if v<0],zeros=[i for i,v in enumerate(c)if v>0])))
        O.append(V)
        print(name,[[([w['t'],len(w['orders']),min(w['orders'])])for w in q['finite']]for q in V['modes']],len(V['modes'][0]['at_infinity']['poles']),flush=True)
    Path('DPS48-CURVE-PAIR-POLES-EXACT.json').write_text(json.dumps(dict(curves=O,finite_all_regular_pair_ranks=48,fields='characteristic-zero algebraic closure',scope='48 supplied products only, fixed two legs individually. No result on higher-dimensional charts, moving two axes, limits with pole subtraction or global rank.'),indent=2)+'\n')
if __name__=='__main__':main()
