"""Audit E's additional A2 merge orbits using D's independent sum-fill engine."""
from pathlib import Path
from functools import lru_cache as memo
from collections import Counter
import json
import sympy as sp
from audit_E_partial_C17 import S,T,Partial,E,D,tagify,types_for,check_inverse
def tag(t):return t[0],tuple(t[1]),t[2]
F=json.load((E/'six-cut-partial-scout-d9.json').open());sc=F['results'][4];d=F['d']
ss0,_=S.get_seed();[S.cuts.append(S0) for S0 in []]
from audit_E_sum_bridge import Cut
for k,ss in enumerate(ss0,1):S.cuts.append(Cut(k,ss))
C=Partial(sc,d);S.cuts.append(C);ax=sc['cut'][0];coord=C.coord
prior={S.decode(tagify(t)) for k in json.load(open(E/'five-cut-death-seed.json'))['stages'] for t,_,_ in k}
prior|={S.decode(tagify(t)) for t,_,_ in sc['death_seed']}
after5=json.load(open(E/'five-cut-symbolic-relations.json'))
D7=json.load(open(E/'five-cut-relations-m9.json'))['relations']
Z=[]
for p in after5:
    if 'merge' in p:
        u,v=map(tag,p['merge']);c=S.K.from_expr(sp.sympify(p['coeff']))
        Z.append((1,u,{v:c}));prior.add(u)
    else:
        Z.append((p['factor'],tag(p['pivot']),{tag(k):S.K.from_expr(sp.sympify(v)) for k,v in p['relation']}))
        prior|={S.decode(tagify(t)) for t in D7[p['stage']]['drop_symbols']}
@memo(None)
def live(s,j,t,u,v):
    if s==0:return S.co(6,j,t,u,v)
    fac,p,c=Z[s-1];x=live(s-1,j,t,u,v)
    if fac==j and c.get(t,S.zero): x-=c[t]*live(s-1,j,p,u,v)
    return x
def val(j,t,u,v):return live(len(Z),j,t,u,v)
B={('boundary',(2,),k) for k in (0,14,15,16,23)}
E2=json.load((E/'partial-a2-merge-certificate-e12.json').open())
seen=set();count=Counter();N=0;rows=[]
for r in E2['steps']:
    assert r['valid'];s,t=tag(r['src']),tag(r['dst']);j=r['factor']
    assert s not in prior|seen|B and t not in prior|seen|B
    seen|={s,t}
    assert S.vs(*s[1])==S.vs(*t[1])
    v=1
    for k,c in zip(((j+1)%3,(j+2)%3),r['factor_ratios'],strict=True):
        assert c in ('-1','1')
        p=types_for(s,k,ax,coord);assert p==types_for(t,k,ax,coord)
        assert any(val(k,s,u,v) for u,v in p)
        assert all(val(k,t,u,v)==int(c)*val(k,s,u,v) for u,v in p)
        v*=int(c);N+=len(p)
    assert v==int(r['ratio'])
    w=types_for(s,j,ax,coord)
    assert any(val(j,s,u,v)+int(r['ratio'])*val(j,t,u,v) for u,v in w)
    count[len(S.vs(*s[1]))]+=1
    rows.append(dict(src=s,dst=t,ratio=v))
assert count=={0:6,1:2}
o=dict(domain='integer d>=6',mode='E-A2+C17+E12',checked_pair_coefficients=N,eliminated_orbits=dict(count),
    bound='R(2d)-46d-14',merges=rows,disjoint_from_C17=True)
(D/'audit_E_A2_pairmerge_symbolic_result.json').write_text(json.dumps(o,indent=2)+'\n')
print(o)
