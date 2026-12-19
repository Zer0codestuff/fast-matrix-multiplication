"""Audit final Laurent tape coefficients and exact source partition, without running branch A."""
from pathlib import Path
from collections import Counter
import itertools,json,hashlib,math
from functools import reduce
from itertools import product
from time import monotonic

A=Path('../astra-A');t0=monotonic()
F=A/'FMM-A682-full-779-border309-simultaneous-exact.json'
J=json.loads(F.read_text())
assert J['shape']==[7,7,9] and J['scale_power']==3
D=(49,63,63)
R=A/J['physical_anchor_source'];Z=json.loads(R.read_text())
assert hashlib.sha256(R.read_bytes()).hexdigest()==J['source_sha']
assert Z['n']==J['shape'] and Z['m']==313
assert all(len(Z[k])==313 for k in 'uvw')
K=json.loads((A/'FMM-A506-odd-denominator-four-core-alignment.json').read_text())
S=json.loads((A/K['source']).read_text())
I=[list(x['slots'])for x in S['cores']]
anchor=J['plain_anchor_indices']
assert all(len(v)==15 for v in I)
assert sorted(anchor+sum(I,[]))==list(range(313))
def const(idx):
    P=Counter()
    for i in idx:
        a,b,c=[[(j,v)for j,v in enumerate(Z[k][i])if v]for k in 'uvw']
        for (u,p),(v,q),(w,r)in product(a,b,c):
            P[(u*63+v)*63+w]+=p*q*r
    return +P-(Counter()-P) if False else Counter({k:v for k,v in P.items()if v})
T=Counter()
stats=[]
mono=Counter()
macro=Counter()
for b,block in enumerate(J['macro_polynomial_terms']):
    H=Counter()
    assert len(block)==14
    for term in block:
        assert tuple(map(len,term))==D
        C=[]
        for F in term:
            Z0=[]
            for j,p in enumerate(F):
                pos=set()
                for e,x in p:
                    assert isinstance(e,int) and isinstance(x,int) and e>=0 and x and e not in pos
                    pos.add(e);Z0.append((j,e,x))
            assert Z0;C.append(Z0)
        valuation=sum(min(e for j,e,v in z)for z in C)
        # One term can have valuation<3; only the full polynomial has no lower terms.
        mono[valuation]+=1
        for (a,e,p),(b0,f,q),(c,g,r) in product(*C):
            H[e+f+g,(a*63+b0)*63+c]+=p*q*r
    L=Counter({i:v for (e,i),v in H.items()if e==3 and v})
    assert not any(v for (e,i),v in H.items()if e<3)
    assert L==const(I[b]),b
    macro.update(H)
    stats.append(dict(block=b,multiplications=len(block),leading_nnz=len(L),higher_nnz=sum(bool(v)for(e,i),v in H.items()if e>3)))
for i,p in const(anchor).items():T[3,i]+=p
T.update(macro)
target={(a*7+b)*63*63+(b*9+c)*63+(c*7+a):1 for a,b,c in product(range(7),range(7),range(9))}
assert all(T[3,i]==target.get(i,0)for i in range(math.prod(D)))
assert set((e,i)for (e,i),v in T.items()if v and e<3)==set()
assert len(anchor)+sum(z['multiplications']for z in stats)==309
def levels(C):
    E={}
    for (p,i),v in C.items():
       if v:E.setdefault(p,[]).append(v)
    return {p:{'nonzero':len(v),'content':reduce(math.gcd,map(abs,v),0),'max_abs':max(map(abs,v))}for p,v in sorted(E.items())}
M=levels(macro);Q=levels(T)
assert {str(p):{k:v for k,v in q.items()if k!='max_abs'}for p,q in M.items()}==J['master_integer_coefficients']
assert list(Q)==[3,4,5,6,8] and Q[3]['nonzero']==441 and Q[4]['content']==1
assert max(Q)-3==J['normalized_error_degree'] and min(p for p in Q if p>3)-3==J['error_order']
out={'shape':J['shape'],'rank_budget':309,'number_of_fixed_terms':len(anchor),'polynomial_terms':sum(mono.values()),'native_axis':D,'coefficients_per_degree':math.prod(D),'degree_coefficients':Q,'macro_degree_coefficients':M,'four_block_exact_equalities':stats,'individual_monomial_valuation_distribution':dict(mono),'anchor_sha256':J['source_sha'],'tape_sha256':hashlib.sha256((A/'FMM-A682-full-779-border309-simultaneous-exact.json').read_bytes()).hexdigest(),'elapsed_seconds':monotonic()-t0}
Path('audit_A682_border309_all_laurent_independent.json').write_text(json.dumps(out,indent=2)+'\n')
print(out,flush=True)
