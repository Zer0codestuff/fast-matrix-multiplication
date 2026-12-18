"""Verify C56 atlas completeness metadata and pure-grade specialization bounds."""
import json
from itertools import product
from pathlib import Path
import sympy as sp
from fmm_v4_exact_prefix_pure import run
tau=sp.symbols('tau',nonzero=True)
E=((0,3),(1,2))
G=json.loads(Path('C-FMM-55-threefree-genericslope-a2.json').read_text())
S=json.loads(Path('C-FMM-55-slope--1-a2.json').read_text())
O=[]
for e,p in product(E,range(4)):
    R=run(e,p,tau)[2]
    allowed={0,-1}
    for v in R['rank_minors']:
        a,b=sp.fraction(sp.cancel(v))
        assert set(sp.solve(a,tau))<=allowed and set(sp.solve(b,tau))<=allowed
    # Result contains every nonzero linear determinant branch of the exact
    # generic row-reduced pure pattern. Only tau = 0 or -1 can be exceptional.
    D=[x for x in G if x['extra']==list(e) and x['pivot']==p]
    assert len(D)==2==len(sp.factor_list(R['det_symbolic'])[1])
    for r in D:
        assert not r['generic'] and not r['curves']
        for f in r['exceptional_tau']:
            assert set(sp.solve(sp.sympify(f,locals={'tau':tau}),tau))<=allowed
    P=[x for x in S if x['extra']==list(e) and x['pivot']==p]
    rs=run(e,p,-1)[2]
    expected=1 if not rs['possible'] else len(sp.factor_list(rs['det_symbolic'])[1])
    assert len(P)==expected
    for r in P:assert not(r.get('generic') or r.get('special'))
    O.append(dict(extra=e,pivot=p,rank_minors=[str(x) for x in R['rank_minors']],generic=len(D),at_minus_one=len(P)))
Path('C-FMM-56-threefree-certificate-summary.json').write_text(json.dumps(O,indent=2))
print('8 assignments, 16 generic branches and 12 checks at tau=-1; zero completions')
