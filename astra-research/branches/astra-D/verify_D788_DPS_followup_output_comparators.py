#!/usr/bin/env python3
"""Measure the exact Eq. (32) output proxy on public DPS 2025 plain formulas."""
from fractions import Fraction as F
from itertools import product, permutations
from pathlib import Path
from math import isqrt
import hashlib, html, json, re

src=Path('audit_D786_strassen_sharp_schatten.py').read_text().split('raw_u=')[0]
exec(src)
d=Path('d787-prior-DPS2506.html').read_bytes()
sha=hashlib.sha256(d).hexdigest()
raw=d.decode()
rt=K(0,1)
def parse_entry(tex):
    tex=tex.replace('{-}','-').replace(' ','').replace('\n','')
    if tex.startswith('{') and tex.endswith('}'):tex=tex[1:-1]
    neg=tex.startswith('-')
    if neg:tex=tex[1:]
    def term(s):
        if s==r'\sqrt{3}':return rt
        return K(int(s))
    if tex.startswith(r'\frac'):
        a,b=re.fullmatch(r'\\frac\{(\\sqrt\{3\}|[0-9]+)\}\{(\\sqrt\{3\}|[0-9]+)\}',tex).groups()
        v=term(a)/term(b)
    else:v=term(tex)
    return -v if neg else v

def matlist(n):
    label=f'S{4 if n==98 else 5}.E{n}'
    off=raw.index(f'id="{label}"')
    val=re.findall(r'<math[^>]*?alttext="([^"]+)"',raw[off:off+100000])
    vals=list(map(html.unescape,val[:2 if n in [103,104] else 1]))
    mats=[]
    for te in vals:
        for form in re.findall(r'\\begin\{(?:smallmatrix|bmatrix)\}(.*?)\\end\{(?:smallmatrix|bmatrix)\}',te,re.S):
            mats.append([[parse_entry(w.strip()) for w in row.strip().split('&')] for row in form.strip().split(r'\\') if row.strip()])
    assert len(mats)==3
    if len(mats[2])==4:
        mats[2]=[list(row) for row in zip(*mats[2])]
    assert all(len(m)==7 and all(len(row)==4 for row in m) for m in mats)
    return mats

def qi(v):
    assert isinstance(v,K)
    x=v.a
    a,b=F(1732050807568877293527,10**21),F(1732050807568877293528,10**21)
    assert a*a<3<b*b
    X,Y=x+a*v.b,x+b*v.b
    return (min(X,Y),max(X,Y))
def sqrtbr(z):
    scale=10**14
    r=isqrt((z*scale*scale).numerator//(z*scale*scale).denominator)
    return (F(r,scale),F(r+1,scale))
def absbr(x):
    l,u=qi(x)
    return (F(0) if l<=0<=u else min(abs(l),abs(u)),max(abs(l),abs(u)))
def tenok(mats):
    def assert_conventions(ax):
        tf=lambda m:[c if not z else (c[0],c[2],c[1],c[3]) for c in m]
        def xform(m,z):return [(c[0],c[2],c[1],c[3]) if z else c for c in m]
        de=[xform(m,z) for m,z in zip(mats,ax)]
        for ij,jk,ik in product(range(4),repeat=3):
            q=sum(a[ij]*b[jk]*c[ik] for a,b,c in zip(*de))
            if q!=int(ij%2==jk//2 and ij//2==ik//2 and jk%2==ik%2):return False
        return True
    orientations=[x for x in product(range(2),repeat=3) if assert_conventions(x)]
    return orientations

rs=[]
for n in [98,101,102,103,104]:
    mats=matlist(n)
    ori=tenok(mats)
    assert len(ori)==1,(n,ori)
    scopes={}
    # Main column = published output leg. Also test exact cyclic alternatives without changing objective.
    for outmode in [2,0,1]:
        a,b=[j for j in range(3) if j!=outmode]
        zz=[(sum(x*x for x in mats[a][i]),sum(x*x for x in mats[b][i])) for i in range(7)]
        weights=[(sqrtbr(qi(x*y)[0])[0],sqrtbr(qi(x*y)[1])[1]) for x,y in zz]
        coords=[]
        for j in range(4):
            bb=[absbr(mats[outmode][i][j]) for i in range(7)]
            coords.append(tuple(sum(x[p]*y[p] for x,y in zip(weights,bb)) for p in (0,1)))
        lo,hi=max(x[0] for x in coords),max(x[1] for x in coords)
        assert lo>F('5.107935')
        scopes[outmode]={'interval_exact':[str(lo),str(hi)],'approx':[float(lo),float(hi)]}
    rs.append(dict(equation=n,coord_transpose_to_plain_AB=ori[0],matched_output_intervals=scopes))
report={'source':'https://arxiv.org/html/2506.19405v1','source_html_sha256':sha,'raw_formula_results':rs,
        'total_full_Brent_eqs':64*len(rs),
        'scope':'unrotated physical formula representatives and all choices of original output leg, not all gauge orbits; Eq106 is non-MM inner core.'}
Path('verify-D788-DPS-followup-output-comparators.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps([(a['equation'],a['coord_transpose_to_plain_AB'],[(k,v['approx']) for k,v in a['matched_output_intervals'].items()]) for a in rs]))
