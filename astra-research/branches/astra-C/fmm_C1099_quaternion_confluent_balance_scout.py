from fractions import Fraction as F
from collections import defaultdict
from itertools import combinations,product
import json,sys

def add(*ts):
    s={}
    for v in ts:
        for i,c in v.items():
            n=s.get(i,0)+c
            if n:s[i]=n
            elif i in s:del s[i]
    return s
def mul(s,n):
    return {i:c*n for i,c in s.items() if c*n}
def reducer(rows):
    mat={}
    for orig in rows:
        v={p:F(c) for p,c in orig.items()}
        while v:
            i=min(v)
            if i not in mat:
                mat[i]=mul(v,1/v[i]);break
            v=add(v,mul(mat[i],-v[i]))
    def rem(v):
        v=dict(v)
        for i in sorted(mat):
            if i in v:v=add(v,mul(mat[i],-v[i]))
        return v
    return mat,rem

def make(sizes):
    g=tuple(h for h,n in enumerate(sizes) for i in range(n))
    ids=list(range(7))
    inone=lambda I:len({g[i] for i in I})==1
    triples=list(combinations(ids,3))
    pairs=[p for p in combinations(ids,2) if inone(p)]
    names=[]
    def v(*x):
        if x not in names:names.append(x)
        return {names.index(x):1}
    def d(a,p):
        p=tuple(sorted(p))
        return v('d',a,p) if inone(p) else {}
    def ell(a,I):
        return v('l',a,I) if inone(I) else {}
    def Xi(a,J):
        J=tuple(sorted(J))
        if inone(J):return v('xi',a,J)
        II=[I for I in combinations(J,3) if inone(I)]
        if II:
            I=II[0];j=next(x for x in J if x not in I)
            return add(ell(a,I),v('eta',a,I,j))
        return {}
    def actualD(a,J):
        return add(*(d(a,P) for P in combinations(J,2)),Xi(a,J))
    def pivot(a,I):
        return add(*(d(a,P) for P in combinations(I,2)),ell(a,I))
    eq=[]
    for a in range(3):
        for I in triples:
            J=tuple(i for i in ids if i not in I)
            eq.append(add(*(v('u',j) for j in J),*(actualD(a,tuple(sorted(I+(j,)))) for j in J),mul(pivot(a,I),-4),
                    actualD((a+1)%3,J),actualD((a+2)%3,J)))
    target=[[v('u',i) for i in ids],[d(a,p) for a in range(3) for p in pairs]]
    check=[v(*n) for n in names if n[0] in ('eta','l','xi')]
    check += [add(d(0,p),mul(d(a,p),-1)) for a in (1,2) for p in pairs]
    check += [add(v('u',i),*(d(0,p) for p in pairs if i in p)) for i in ids]
    mat,rem=reducer(eq)
    rem_eta={n:rem(v(*n)) for n in names if n[0]=='eta'}
    rem_check=[rem(v0) for v0 in check]
    rem_u=[rem(v('u',i)) for i in ids]
    choices=[]
    by={}
    for n,r in rem_eta.items():
        _,a,I,j=n
        if r:by.setdefault((a,I),defaultdict(list))[g[j]].append(r)
    for (a,I),ds in by.items():
        cs=[]
        for allowed in ds:
            # Empty-positive options included since branch keeps eta unconstrained in one group.
            zeroes=[v for h,vs in ds.items() if h!=allowed for v in vs]
            cs.append((allowed,zeroes))
        choices.append(((a,I),cs))
    print("PROFILE",sizes,"variables",len(names),"base_null",len(names)-len(mat),"base_unforced",sum(bool(v) for v in rem_check),"branchproduct", mathprod(len(x) for _,x in choices))
    return names,mat,rem_eta,rem_check,choices

def mathprod(xs):
    k=1
    for x in xs:k*=x
    return k

def main(profiles,pinned=False):
    results=[]
    for sizes in profiles:
        names,mat,rem_eta,check,choices=make(sizes)
        count=mathprod(len(x) for _,x in choices)
        if count>100000:
            results.append({'profile':sizes,'variables':len(names),'base_nullity':len(names)-len(mat),'branches':count,'status':'not enumerated'})
            if pinned: raise AssertionError('not enumerated')
            continue
        fails=[]
        good=0
        residual_nullities=defaultdict(int)
        for br in product(*(x for _,x in choices)):
            added,rem=reducer(v for _,rs in br for v in rs)
            unforced=[rem(v) for v in check if rem(v)]
            residual_nullities[len(names)-len(mat)-len(added)]+=1
            if not unforced:good+=1;continue
            if len(fails)<1:
                vals={str(n):{str(names[i]):str(c) for i,c in rem(v).items()} for n,v in rem_eta.items() if rem(v)}
                fails.append({'active':[ (str(choices[i][0]),a) for i,(a,_) in enumerate(br)],'eta':vals,
                    'unforced':[ {str(names[i]):str(c) for i,c in v.items()} for v in unforced[:3]]})
        result={'profile':sizes,'variables':len(names),'base_nullity':len(names)-len(mat),'branches':count,
                'tight':good,'nonzero_target':count-good,'residual_nullities':dict(residual_nullities),'sample':fails}
        print(result)
        results.append(result)
        if pinned: assert good==count
    if pinned:
        with open('C-FMM-1099-EXACT-BALANCE-CONTROLS.json','w') as f:json.dump(results,f,indent=2,sort_keys=True)
if __name__=='__main__':
    pinned='--verified' in sys.argv
    main([tuple(map(int,s)) for s in sys.argv[1:] if s!='--verified'] or [(3,2,2),(3,3,1),(4,2,1)],pinned)
