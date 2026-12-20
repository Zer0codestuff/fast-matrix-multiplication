"""Assemble the second complete scope; independently recover both actual paid helper terms."""
import json,itertools
from pathlib import Path
import sympy as sp
def load(f):return json.load(open(f))
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def must_eq(A,B):assert A.cols==B.cols==A.row_join(B).rank()
def st(V,n):return sp.Matrix.hstack(*V)if V else sp.zeros(n,0)
def id0(z):return tuple(z['profile']),tuple(z['visible_distribution'])
h=[17,236,243,248,249]
F=load('FMM-A675-native-signed-aligned-full-313-exact.json')
I=load('FMM-A849-universal-core-rank14-linear-substitution.json')['packet']
D=next(x for x in load('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json')if x['helpers']==h)
C=next(x for x in load('FMM-A1002-projection-koszul-cuts-e3-offset0.json')if x['helpers']==h)
A=load('FMM-A1040-independent-projection-geometry-second.json')
assert A['helpers']==h and A['projected_rank_witnesses']==len(C['cuts'])
n=len(D['lines']);all0=(1<<n)-1
def mask(g):return sum(1<<j for j in g)
def norm(g):return tuple(sorted(set((u,v)for u,v in g if u and v<=15)))
clauses={norm([(mask(z['sup']),z['rank']-3)])for z in C['cuts'] if z['rank']>3}
G=[z for f in ('FMM-A1047-joint-projected-saturation-cover-offset1.json','FMM-A1052-transfer-geometry-first-batch.json','FMM-A1052-transfer-geometry-second-batch.json')for o in load(f)if o['helpers']==h for z in o['proofs']]
assert A['independently_checked_saturation_clauses']==len(G)
for z in G:
    w=[(mask(C['cuts'][j]['sup']),C['cuts'][j]['rank']-2)for j in z['tight']]
    if z['group']<n:
        w.append((all0^(1<<z['group']),15-z['dimension_upper']))
    assert all(v>0 for u,v in w)
    clauses.add(norm(w))
t=iter(map(int,Path('FMM-A1054-transfer-capacity-cover-offset1-round2.txt').read_text().split()))
assert next(t)==1 and next(t)==n
rows=next(t);assert [next(t)for _ in range(5)]==h
original={tuple((next(t),next(t))for _ in range(next(t)))for __ in range(rows)};assert next(t,None)is None
assert original==clauses and len(clauses)==2036
lines=Path('FMM-A1054-second-three-external-capacity-atlas-round2.log').read_text().splitlines()
assert lines[-1]=='0 axis 1 helpers 17 236 243 248 249 complete 162423 solutions 15'
capacities={tuple(map(int,l.split()[1:]))for l in lines if l.startswith('CAPACITY ')}
assert len(capacities)==15 and all(len(m)==n and sum(m)==15 for m in capacities)
for m in capacities:
    assert all(any(sum(x for i,x in enumerate(m)if (M>>i)&1)>=b for M,b in g)for g in clauses)
direct={tuple(z['profile'])for z in load('FMM-A1014-independent-invisible-exterior-A1059.json')if z['helpers']==h and z['verified']}
assert len(direct)==11 and direct<=capacities
C0={id0(z):z for z in load('FMM-A1061-visible-exterior-branches-offset1.json')}
V0={id0(z):z for z in load('FMM-A1089-independent-second-visible-cover.json')if z['verified']}
assert set(C0)==set(V0) and set(k[0]for k in C0)==capacities-direct and len(C0)==10
small={id0(z)for z in load('FMM-A1071-independent-visible-multiplicities.json')if z['verified']}
prop={id0(z):z for z in load('FMM-A1066-independent-second-middle-base.json')if z['verified']}
fixed={k for k,z in prop.items()if z['reason']!='verified-spaces'}
assert len(small)==4 and len(fixed)==3
need=set(C0)-small-fixed;assert len(need)==3 and all(k[1]==(1,)for k in need)
all_leaf={id0(z):z for z in load('FMM-A1063-second-two-invisible-pencils-offset1.json')}
sub0={id0(z):z for z in load('FMM-A1067-independent-second-invisible-pencils-base.json')if z['verified']}
assert set(all_leaf)==set(sub0)==need
JO=load('FMM-A1069-second-two-invisible-subcharts.json');assert len(JO)==6
A={id0(z):z for z in load('FMM-A1064-second-joint-middle-direction-base.json')if id0(z) in need and z['proof']is None}
for k in need:
    assert len(all_leaf[k]['paired_leaves'])==sub0[k]['states']==2
    for z in all_leaf[k]['paired_leaves']:
        B={int(i):list(map(read,v))for i,v in A[k]['final'].items()}
        for i,v in enumerate(z['spaces']):
            M=B[n+i+1][1];Q=read(v);KK=st(Q.T.nullspace(),Q.rows).T*M
            B[n+i+1][1]=M*st(KK.nullspace(),M.cols)
        done=False
        for J in JO:
            if id0(J)!=k:continue
            BB={int(j):[read(c[0]),sp.Matrix(D['lines'][int(j)]),read(c[1])]for j,c in J['native_bases'].items()}
            for i,M in enumerate(J['external_bases']):BB[n+i]=list(map(read,M))
            if all(x.cols==y.cols==x.row_join(y).rank()for j in B for x,y in zip(B[j],BB[j])):done=True
        assert done
spent={z['subchart']for z in load('FMM-A1073-second-independent-split-axis-base.json')if z['verified']}
assert spent=={2,3,4,5}
q=load('FMM-A1080-exact-independent-visible-scalar-replay.json')
assert q['leaf0_leaf1_equal_after_invisible_swap']
p=load('FMM-A1086-independent-scalar-feedback.json')
a=load('FMM-A1087-independent-four-dyad-affines.json')
assert p['verified'] and a['all_verified'] and a['subchart']==0 and p['profile']==q['profile']==a['profile']==next(z for z in JO if z['subchart']==0)['profile']
B0=load('FMM-A1078-visible-scalar-feedback-base.json')['final']
R=[sp.Matrix([F[k][i]for i in I+h])for k in 'uvw'];U,V,W=[B[:,list(B.rref()[1])]for B in R]
matched=[]
for j,slot in [('12',236),('14',248)]:
    z=a['fixed'][j];assert z['free']==0
    f=[read(B0[j][0]),read(z['offset']),read(B0[j][2])]
    t=(I+h).index(slot)
    # Verify the scalar-weighted elementary tensor, not only projective data.
    assert all(sp.prod(f[k][a]for k,a in enumerate(j0))==sp.prod(M[t,a]for M,a in zip((U,V,W),j0))for j0 in itertools.product(range(U.cols),range(V.cols),range(W.cols)))
    matched.append(slot)
H=[v for v in h if v not in matched];assert H==[17,243,249]
def ranks(X):return [sp.Matrix([F[k][i]for i in I+X]).rank()for k in 'uvw']
peel=[]
for x in [17,249,243]:
    M=[j for j in H if j!=x];u,v=ranks(H),ranks(M)
    assert sum(a-b==1 for a,b in zip(u,v))>=2
    peel.append(dict(slot=x,before=u,after=v))
    H=M
assert not H and ranks(H)==[11,9,8]
out=dict(helpers=h,field='Q and C',frozen_outer_slots=294,original_products=19,test_length=18,necessary_exterior_middle_products_at_least=4,
         clauses=len(clauses),atlas_profiles=len(capacities),quotiens_closed=len(direct),visible_charts=len(C0),
         independently_closed_four_of_six_invisible_leaves=sorted(spent),final_exchangeable_leaves=[0,1],
         exact_recovered_native_slots=matched,peels=peel,remainder_rank_lower=17,remainder_paid_upper=16)
with Path('FMM-A1090-complete-second-three-exterior-certificate.json').open('x')as file:json.dump(out,file,indent=2);file.write('\n')
print(out,flush=True)
