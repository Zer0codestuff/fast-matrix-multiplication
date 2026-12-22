from fmm_C1099_quaternion_confluent_balance_scout import *
from itertools import permutations

def scout(sizes,run=False):
    ns,mat,meta,cc,choices=make(sizes)
    g=tuple(h for h,n in enumerate(sizes) for i in range(n))
    ids=list(range(7))
    inone=lambda I:len({g[i] for i in I})==1
    triples=list(combinations(ids,3))
    pairs=[p for p in combinations(ids,2) if inone(p)]
    ix={n:i for i,n in enumerate(ns)}
    def v(*x):return {ix[x]:1}
    def d(a,i,j):
        return v('d',a,tuple(sorted((i,j)))) if i!=j and g[i]==g[j] else {}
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
    def D(a,J):return add(*(d(a,*P) for P in combinations(J,2)),Xi(a,J))
    def K(a,I):return add(*(d(a,*P) for P in combinations(I,2)),ell(a,I))
    def ev(a,I,k):return add(D(a,tuple(sorted(I+(k,)))),mul(K(a,I),-1))
    neq=[]; cut=[]
    for a,b in combinations(range(3),2):
        for I in triples:
            for H in triples:
                R=[k for k in ids if k not in I and k not in H]
                vals=[add(v('u',k),ev(a,I,k),ev(b,H,k)) for k in R]
                if len(vals)==1:cut.extend(vals)
                else:neq.append(vals)
    if sizes==(6,1) and '--pure-eta-zero' in sys.argv:
        cut.extend(v(*n) for n in ns if n[0]=='eta')
    eq,rem=reducer([*mat.values(),*cut])
    check=[v(*n) for n in ns if n[0] in ('eta','l','xi')]
    check += [add(d(0,*p),mul(d(a,*p),-1)) for a in (1,2) for p in pairs]
    check += [add(v('u',i),*(d(0,*p) for p in pairs if i in p)) for i in ids]
    print('AFTER DIVISION SINGLE',sizes,'nullity',len(ns)-len(eq),'target_unforced',sum(bool(rem(c)) for c in check),flush=True)
    stats=dict(profile=sizes,nullity=len(ns)-len(eq),unforced=sum(bool(rem(c)) for c in check))
    if '--forms' in sys.argv:
        free_names=[str(n) for i,n in enumerate(ns) if i not in eq]
        print('FREE',free_names,flush=True)
        for ii,n in enumerate(ns):
            if (n[0]!='d' and (n[1]==0 or n[0]=='u')) or (n[0]=='d' and n[1] and rem(add(v(*n),mul(v('d',0,n[-1]),-1)))):
                print('FORM',n,[(ns[j],str(c)) for j,c in rem({ii:1}).items()],flush=True)
    if sizes in ((4,3),(5,2)):
        X=set(range(sizes[0]))
        xi=v('xi',0,(0,1,2,3))
        for a in range(3):
            for P in pairs:
                assert not rem(add(d(a,*P),mul(d(0,*P),-1)))
        for n in ns:
            kind=n[0]
            if kind in ('eta','l','xi'):
                ratio={'eta':F(-1,4),'l':F(1,2),'xi':F(1)}[kind]
                assert not rem(add(v(*n),mul(xi,-ratio)))
        for i in ids:
            ratio = (F(-1,4) if i in X else F(0)) if sizes==(4,3) else (F(-1,2) if i in X else F(1,4))
            assert not rem(add(v('u',i),*(d(0,*P) for P in pairs if i in P),mul(xi,-ratio)))
        assert len(ns)-len(eq)==len(pairs)+1
        stats['exact_valuation_formulas_checked']=True
    if sizes==(6,1) and '--pure-eta-zero' in sys.argv:
        assert len(ns)-len(eq)==15
        assert all(not rem(c) for c in check)
        stats['exact_valuation_formulas_checked']=True
    if not run:return stats
    import z3
    free={i:z3.Real('x'+str(i)) for i in range(len(ns)) if i not in eq}
    cache={}
    basis_rem=[rem({i:1}) for i in range(len(ns))]
    def Z(v0):
        k=tuple(sorted(v0.items()))
        if k not in cache:
            q=add(*(mul(basis_rem[i],c) for i,c in v0.items()))
            cache[k]=z3.Sum([z3.RealVal(str(c))*free[i] for i,c in q.items()]) if q else z3.RealVal(0)
        return cache[k]
    solver=z3.SolverFor('QF_LRA')
    solver.set('timeout',60000)
    def trop(vs,bound):
        solver.add(z3.Or(z3.And(*[y>=bound for y in vs]),*[z3.And(vs[i]==vs[j],*[vs[i]<=z for z in vs]) for i,j in combinations(range(len(vs)),2)]))
    const=z3.RealVal(1)
    for a in range(3):
        for i,j in pairs:solver.add(Z(d(a,i,j))>0)
        for I in triples:
            solver.add(Z(K(a,I))>=0)
            for k in ids:
                if k not in I:solver.add(Z(ev(a,I,k))>=-1)
            if inone(I):
                ds=[Z(d(a,i,j)) for i,j in combinations(I,2)]
                solver.add(z3.Or(*[z3.And(ds[i]==ds[j],*[ds[i]<=v for v in ds]) for i,j in combinations(range(3),2)]))
        for n in ns:
            if n[0]=='eta' and n[1]==a:solver.add(Z(v(*n))>=0)
        for P in combinations(ids,2):
            R=[i for i in ids if i not in P]
            for t in combinations(R,4):
                x,y,z,w=t
                vals=[Z(add(D(a,P+(x,y)),D(a,P+(z,w)))),
                      Z(add(D(a,P+(x,z)),D(a,P+(y,w)))),
                      Z(add(D(a,P+(x,w)),D(a,P+(y,z))))]
                solver.add(z3.Or(*[z3.And(vals[i]==vals[j],*[vals[i]<=v for v in vals]) for i,j in combinations(range(3),2)]))
    for va in neq:solver.add(z3.Or(*[Z(x)<=0 for x in va]))
    for a in range(3):
        b,c=(a+1)%3,(a+2)%3
        for I in triples:
            J=[x for x in ids if x not in I]
            for i,j in product(ids,repeat=2):
                vals=[Z(add(v('u',k),ev(a,I,k),d(b,k,i),d(c,k,j))) for k in J if k not in (i,j)]
                trop(vals,const)
    for i,j,k in product(ids,repeat=3):
        vals=[Z(add(v('u',s),d(0,s,i),d(1,s,j),d(2,s,k))) for s in ids if s not in (i,j,k)]
        trop(vals,2)
    if any(rem(c) for c in check):
        solver.push()
        solver.add(z3.Or(*[Z(c)!=0 for c in check if rem(c)]))
        result=solver.check()
        stats['nonuniform']=str(result)
        if result==z3.sat:
            m=solver.model()
            stats['witness']={str(ns[i]):str(m.eval(Z({i:1}),model_completion=True)) for i in range(len(ns))}
        solver.pop()
    result=solver.check()
    stats['any']=str(result)
    if result==z3.sat and 'witness' not in stats:
        m=solver.model();stats['witness']={str(ns[i]):str(m.eval(Z({i:1}),model_completion=True)) for i in range(len(ns))}
    print('OUTCOME',sizes,stats.get('any'),stats.get('nonuniform'),flush=True)
    return stats

if __name__=='__main__':
    args=[x for x in sys.argv[1:] if x not in ('--lra','--forms','--pure-eta-zero')]
    profiles=[tuple(map(int,s)) for s in args] or [(4,3),(5,2),(6,1)]
    stats=[scout(s,'--lra' in sys.argv) for s in profiles]
    print(json.dumps([{k:v for k,v in x.items() if k!='witness'} for x in stats],indent=2))
    if '--lra' in sys.argv:
        with open('C-FMM-1105-TWO-LEVEL-SCOUT.json','w') as f:json.dump(stats,f,indent=2)
