"""Assemble the third complete scope; all eleven visible branches independently replayed."""
import json,itertools
from pathlib import Path
import sympy as sp
def load(f):return json.load(open(f))
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def must_eq(A,B):assert A.cols==B.cols==A.row_join(B).rank()
def st(V,n):return sp.Matrix.hstack(*V)if V else sp.zeros(n,0)
def id0(z):return tuple(z['profile']),tuple(z['visible_distribution'])
h=[17,242,243,245,249]
F=load('FMM-A675-native-signed-aligned-full-313-exact.json')
I=load('FMM-A849-universal-core-rank14-linear-substitution.json')['packet']
D=next(x for x in load('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json')if x['helpers']==h)
C=next(x for x in load('FMM-A1002-projection-koszul-cuts-e3-offset2.json')if x['helpers']==h)
A=load('FMM-A1040-independent-projection-geometry-third.json')
assert A['helpers']==h and A['projected_rank_witnesses']==len(C['cuts'])
n=len(D['lines']);all0=(1<<n)-1
def mask(g):return sum(1<<j for j in g)
def norm(g):return tuple(sorted(set((u,v)for u,v in g if u and v<=15)))
clauses={norm([(mask(z['sup']),z['rank']-3)])for z in C['cuts'] if z['rank']>3}
G=[z for f in ('FMM-A1093-geometry-2-3-batch1.json',)for o in load(f)if o['helpers']==h for z in o['proofs']]
assert A['independently_checked_saturation_clauses']==len(G)
for z in G:
    w=[(mask(C['cuts'][j]['sup']),C['cuts'][j]['rank']-2)for j in z['tight']]
    if z['group']<n:
        w.append((all0^(1<<z['group']),15-z['dimension_upper']))
    assert all(v>0 for u,v in w)
    clauses.add(norm(w))
t=iter(map(int,Path('FMM-A1092-capacity-2-3-batch1.txt').read_text().split()))
assert next(t)==1 and next(t)==n
rows=next(t);assert [next(t)for _ in range(5)]==h
original={tuple((next(t),next(t))for _ in range(next(t)))for __ in range(rows)};assert next(t,None)is None
assert original==clauses and len(clauses)==rows
lines=Path('FMM-A1092-capacity-2-3-batch1-atlas.log').read_text().splitlines()
assert lines[-1]=='0 axis 1 helpers 17 242 243 245 249 complete 164208 solutions 17'
capacities={tuple(map(int,l.split()[1:]))for l in lines if l.startswith('CAPACITY ')}
assert len(capacities)==17 and all(len(m)==n and sum(m)==15 for m in capacities)
for m in capacities:
    assert all(any(sum(x for i,x in enumerate(m)if (M>>i)&1)>=b for M,b in g)for g in clauses)
direct={tuple(z['profile'])for z in load('FMM-A1014-independent-invisible-exterior-A1099.json')if z['helpers']==h and z['verified']}
assert len(direct)==12 and direct<=capacities
C0={id0(z):z for z in load('FMM-A1101-visible-exterior-branches-offset2.json')}
V0={id0(z):z for z in load('FMM-A1108-independent-third-visible-cover.json')if z['verified']}
assert set(C0)==set(V0) and set(k[0]for k in C0)==capacities-direct and len(C0)==11
P={id0(z):z for z in load('FMM-A1109-independent-third-middle-base.json')if z['verified']}
A0={k for k,z in P.items()if z['reason']!='verified-spaces'}
A1={id0(z)for z in load('FMM-A1110-third-independent-split-axis-base.json')if z['verified']}
assert set(P)==set(C0) and len(A0)==7 and len(A1)==4 and A0.isdisjoint(A1) and A0|A1==set(C0)
out=dict(helpers=h,field='Q and C',frozen_outer_slots=294,original_products=19,test_length=18,necessary_exterior_middle_products_at_least=4,
         clauses=rows,atlas_profiles=len(capacities),quotients_closed=len(direct),visible_charts=len(C0),
         independently_closed_by_middle_confinement=len(A0),independently_closed_by_split_axes=len(A1))
with Path('FMM-A1116-complete-third-three-exterior-certificate.json').open('x')as file:json.dump(out,file,indent=2);file.write('\n')
print(out,flush=True)
