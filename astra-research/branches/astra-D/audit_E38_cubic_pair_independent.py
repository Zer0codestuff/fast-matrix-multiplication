"""Independent, no E imports: formal 14-term identities, tag census, local exact replay."""
from collections import defaultdict, Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import gzip, json, math

E=Path('../astra-E')
def tag(g):
    k,V,r=g[0],tuple(g[1]),g[2]
    if k=='cube':V=min(V[i:]+V[:i] for i in range(len(V)))
    return k,V,r

def factor(gen, g, leg):
    kind,V,s=g
    if kind=='edge':
        j,k=V
        q={2: (((-1,2),(-1,3)),((1,1),(1,3))),7: (((1,0),(1,1)),((1,0),(1,2)))}[s][leg-1]
        args=[(sign,b,j,k) for sign,b in q]
    else:
        i,j,k=V
        if kind=='cube': args=[(1,3*s,*e) for e in ((i,j),(j,k),(k,i))]
        else:
            assert kind=='tri'
            if leg==1: args=[(1,2-s,i,j),(1,1+s,j,k),(-1,3*s,k,i)]
            else: args=[(1,2-s,k,i),(1,1+s,i,j),(-1,3*s,j,k)]
        if leg==2 and s:args=[(-a,b,c,d) for a,b,c,d in args]
    out=defaultdict(int)
    for a,b,i,j in args:
        if leg==1:out[i,j,b]+=a
        else:out[i,j,b//2]+=a*(-1 if b%2 else 1)
    return {i:c for i,c in out.items() if c}

def tensor_sum(factors):
    out=defaultdict(int)
    for w,a,b in factors:
        for i,j in product(a,b):out[i,j]+=w*a[i]*b[j]
    return out

def echelon(A):
    basis={}
    for F in A:
        vect={k:Fraction(c) for k,c in F.items() if c}
        while vect:
            j=min(vect);c=vect[j]
            if j not in basis:
                basis[j]={k:v/c for k,v in vect.items()}
                break
            for k,v in basis[j].items():
                a=vect.get(k,0)-c*v
                if a:vect[k]=a
                else:vect.pop(k,None)
    return len(basis)

def cohorts(d,S):
    S=set(S);A=set();C=set()
    for h in S:
        A|={('edge',(h,j),s) for j in range(d) if j!=h for s in (0,3)}
        A|={('column',(h,j),4) for j in range(d+1) if j!=h}
        A|={('boundary',(h,),15),('vert',(h,),1),('vert',(h,),3)}
        C|={('edge',(j,h),s) for j in range(d) if j!=h for s in (1,6) if (j,s)!=(0,1)}
        C|={('boundary',(h,),s) for s in (23,27)}
        C|={('vert',(h,),s) for s in (1,2,4,5)}
    if 3 in S:A|={('tri',(h,2,3),1) for h in (S-{3})|{0}}
    C|={('edge',(i,j),s) for i in S for j in S if i!=j for s in (4,11)}
    return A,C

def realize(g,T):
    k,V,s=g;x=tuple(T[i] for i in V)
    return k, min(x[i:]+x[:i] for i in range(3)) if k=='cube' else x,s

def physical_fill_pivots(S,d):
    S=set(S);raw=[(0,1,2)]
    raw+= [(0,h,d) for h in S]
    for h in S:
        raw += [(0,h,j) if j!=0 else (1,h,0) for j in range(d) if j not in S and (h,j) not in ((3,0),(3,2))]
    raw += [(0,h,j) for h in S-{3} for j in S-{h}]
    piv = {('cube',min(x[i:]+x[:i] for i in range(3)),0) for x in raw}
    assert len(raw)==len(piv)==len(S)*(d-1)
    return piv

def source(path):
    with gzip.open(path,'rt') as f:
        magic,a,b,c,r=f.readline().split(); S=tuple(map(int,(a,b,c)));assert magic=='FMMQ1'
        A=[]
        for L in f:
            v=iter(map(int,L.split())); w=Fraction(next(v),next(v)); factors=[]
            for _ in range(3):
                n=next(v);d={next(v):next(v) for _ in range(n)};factors.append(d)
            try:next(v);assert False
            except StopIteration:pass
            A.append((w,*factors))
    assert len(A)==int(r)
    return S,A

def tlist(p):
    u=Path(str(p).removesuffix('.txt.gz')+'-tags.json')
    return [tag(g) for g in json.loads(u.read_text())]

def merged_delta(pre,post,recipe):
    S,A=source(pre); H,B=source(post);assert H==S
    X=tlist(pre);Y=tlist(post);assert len(X)==len(A) and len(Y)==len(B)
    A=dict(zip(X,A));B=dict(zip(Y,B))
    J=json.loads(recipe.read_text())
    cuts=tuple(sorted({q for R in J for q in R['source_tag'][1]}))
    expect=[(realize(tag(r['pivot']),z),{realize(tag(g),z) for g,c in r['terms']}) for z in combinations(cuts,3) for r in formal]
    expect=dict(expect);assert len(expect)==2*math.comb(len(cuts),3)==len(J)
    def check(p,T,Q,pivots):
        assert T[p]==1 and set(T)==Q and not (set(T)&pivots-{p})
        v=tensor_sum((c,*A[x][2:]) for x,c in T.items());assert not any(v.values())
        return len(v)
    ns=0
    for r in J:
        p = X[r['source_pivot']]
        assert p==tag(r['source_tag']) and p in expect
        T={X[j]:Fraction(c) for j,c in r['expanded']}
        ns+=check(p,T,expect[p],set(expect))
    final=json.loads(Path(str(post).removesuffix('.txt.gz')+'-recipe.json').read_text())
    RR=[(X[r['pivot']],{X[j]:Fraction(c) for j,c in r['items']}) for r in final['relations']]
    expected_removed={p for p,T in RR}
    assert set(A)-set(B)==expected_removed and not set(B)-set(A)
    add=defaultdict(dict); N=0
    QQ={frozenset(Q) for Q in expect.values()}
    assert len(QQ)==len(RR)
    assert {frozenset(T) for p,T in RR}==QQ
    for p,T in RR:
        N+=check(p,T,set(T),expected_removed)
        h,u,*_=A[p]
        for x,c in T.items():
            if x!=p:add[x][p]=-c*h
    changed=0
    for g,(w,a,b,c) in B.items():
        w0,a0,b0,c0=A[g]
        u={i:w0*h for i,h in a0.items()}
        for p,q in add[g].items():
            for i,h in A[p][1].items():u[i]=u.get(i,0)+q*h
        u={i:h for i,h in u.items() if h}
        aa={i:w*h for i,h in a.items()}
        if (b0,c0)!=(b,c):
            for X0,X1 in ((b0,b),(c0,c)):
                assert X0.keys()==X1.keys()
                p=next(iter(X0));q=Fraction(X1[p],X0[p])
                assert X1=={i:q*h for i,h in X0.items()};aa={i:q*h for i,h in aa.items()}
        assert u==aa,(g,len(u),len(aa))
        changed+=bool(add[g])
    return dict(shape=S,products_before=len(A),products_after=len(B),cuts=cuts,numerically_changed_nonpivots=changed,exact_sparse_pair_rows=N)

formal=json.loads((E/'E38-odd-multishear-cubic-pair-identity.json').read_text())
formal_output=[]
for Q in formal:
    F=[]
    assert len(Q['terms'])==14
    assert {c for g,c in Q['terms']}=={1,-1}
    assert dict((tag(g),c) for g,c in Q['terms'])[tag(Q['pivot'])]==1
    for z,c in Q['terms']:
        g=tag(z);F.append((c,factor(None,g,1),factor(None,g,2)))
    out=tensor_sum(F);assert len(out)==48 and not any(out.values())
    r=echelon([tensor_sum([f]) for f in F]);assert r==13
    formal_output.append(dict(pivot=Q['pivot'], coefficient_rows=len(out), rational_pair_matrix_rank=r))

# Compare identified exact uniform cohorts against actual strong E35 survivor tags.
d=16; strong=E/'32x32x33_m14753_Q_odd_LITA_successive_defect_fill.txt.gz'
survivors=set(tlist(strong));D=json.loads((E/'E38-odd-multi-shear-cohorts-n33.json').read_text())
cohort_samples=[]
for (u,*cuts),raw in D:
    A,C=cohorts(d,cuts);P={tag(g) for g,x in raw}
    if u==1:
        assert P==A|C,(u,cuts,P^(A|C))
    else:
        ss=set.union(*(set.union(*cohorts(d,(x,))) for x in cuts))
        assert P==(A|C)-ss,(u,cuts)
    assert (A|C)<=survivors
    cohort_samples.append((cuts,len(A|C)))
checks=0
for indicator in range(5,101):
    for k in range(1,indicator-3):
        cuts=tuple(range(3,k+3));A,C=cohorts(indicator,cuts)
        assert len(A|C)==k*(5*indicator+4)+2*k*(k-1)
        if indicator>24:continue
        rel=[(realize(tag(Q['pivot']),T),{realize(tag(z),T) for z,c in Q['terms']}) for T in combinations(cuts,3) for Q in formal]
        piv={p for p,G in rel};assert len(piv)==len(rel)==2*math.comb(k,3)
        B=physical_fill_pivots(cuts,indicator)
        assert not ((A|C)&B or (A|C|B)&piv)
        assert all(not (G&piv-{p}) and not (G&B) for p,G in rel)
        if indicator==d:
            assert (piv|B)<=survivors
            assert all(G<=survivors for p,G in rel)
        checks+=len(rel)
physical=[]
for stem,pre,post in [('29x32x33',14489,14487),('53x58x59',76472,76452)]:
    a=E/f'{stem}_m{pre}_Q_odd_LITA_E38-multishears.txt.gz'
    b=E/f'{stem}_m{post}_Q_odd_LITA_E38-cubic-pair-drops.txt.gz'
    physical.append(merged_delta(a,b,Path(str(a).removesuffix('.txt.gz')+'-E38-cubic-specialized-pairs.json')))
out=dict(formal_identities=formal_output,cohort_samples=cohort_samples,cubic_pivot_scope_checks=checks, exact_physical_deltas=physical)
Path('audit_E38_cubic_pair_independent_result.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out),flush=True)
