#!/usr/bin/env python3
"""Combinatorial mask selector; no security application."""
import argparse,itertools,json,math,time
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from pysat.solvers import Cadical195

def allperm():
    out=[]
    for a,b,c in itertools.product(range(1,8),repeat=3):
        zz=[0,a,b,a^b,c,a^c,b^c,a^b^c]
        if len(set(zz))==8:out.append(zz[1:])
    assert len(out)==168
    return out

def allprofiles(q):
    pp=allperm()
    triples=[(a,b,a^b) for a in range(1,8) for b in range(a+1,8) if b<a^b]
    assert len(triples)==7
    out=[]
    for seq in itertools.combinations_with_replacement(range(2,q+1),7):
        if math.prod(seq)>=q**3:continue
        for s in set(itertools.permutations(seq)):
            if any(s[a-1]*s[b-1]*s[c-1]<q for a,b,c in triples):continue
            if any(tuple(s[x-1] for x in p)<s for p in pp):continue
            out.append(s)
    return sorted(out,reverse=True)

def canonical(a,b,c):
    span={0,1}
    bit=2
    for v in (a,b,c):
        if v in span:continue
        if v!=bit:return False
        span.update(t^v for t in tuple(span))
        bit*=2
    return True

def execute(q,cap,seconds_budget=None):
    begin=time.monotonic()
    pool=IDPool()
    with Cadical195() as solver:
        bank={(v,t):pool.id(('b',v,t)) for v in range(1,8) for t in range(1,q)}
        profiles=[(cap,)*7] if cap else allprofiles(q)
        print("q",q,"profiles",len(profiles),"mode",cap,"generate seconds",time.monotonic()-begin,flush=True)
        if not profiles:return {}
        if len(profiles)==1:
            for v,s in enumerate(profiles[0],1):
                for cl in CardEnc.atmost([bank[v,t] for t in range(1,q)],s-1,vpool=pool).clauses:
                    solver.add_clause(cl)
        else:
            flags=[]
            # Reuse every conditional role/cardinality bound across all profiles.
            # Sequential-counter direct "atmost" clauses use private auxiliaries per distinct cap.
            controls={}
            for v in range(1,8):
                for s in sorted({s[v-1] for s in profiles}):
                    c=pool.id(('cap',v,s))
                    controls[v,s]=c
                    for cl in CardEnc.atmost([bank[v,t] for t in range(1,q)],s-1,vpool=pool).clauses:
                        solver.add_clause([-c]+cl)
            for s in profiles:
                f=pool.id(('p',s));flags.append(f)
                for v,c in enumerate(s,1):solver.add_clause([-f,controls[v,c]])
            solver.add_clause(flags)
        for v in range(1,8):solver.add_clause([bank[v,t] for t in range(1,q)])
        selectors={}
        for t in range(1,q):
            choices=[]
            for a,b,c in itertools.product(range(q),repeat=3):
                if t==1 and not canonical(a,b,c):continue
                vv=(t^a,t^b,t^a^b,t^c,t^a^c,t^b^c,t^a^b^c)
                # Maximal caps at least two; no other candidates omitted.
                z=pool.id(('h',t,a,b,c));choices.append(z);selectors[z]=(t,a,b,c)
                for v,x in enumerate(vv,1):
                    if x:solver.add_clause([-z,bank[v,x]])
            solver.add_clause(choices)
        print("vars",solver.nof_vars(),"clauses",solver.nof_clauses(),"setup seconds",time.monotonic()-begin,flush=True)
        if seconds_budget is not None:solver.conf_budget(seconds_budget)
        success=solver.solve() if seconds_budget is None else solver.solve_limited()
        print("status",success,solver.accum_stats(),"seconds",time.monotonic()-begin,flush=True)
        if not success:return {"q":q,"cap":cap,"status":success}
        true=set(v for v in solver.get_model() if v>0)
        data={0:(0,0,0)}
        for v,(t,a,b,c) in selectors.items():
            if v in true:data[t]=(a,b,c)
        assert len(data)==q
        sets=[set() for _ in range(7)]
        for t,(a,b,c) in data.items():
            for j,x in enumerate((t^a,t^b,t^a^b,t^c,t^a^c,t^b^c,t^a^b^c)):
                sets[j].add(x)
        assert all(0 in s for s in sets)
        return {"q":q,"cap":cap,"status":success,"actual_sizes":list(map(len,sets)),"product":math.prod(map(len,sets)),"directions":data}

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("q",type=int)
    ap.add_argument("--cap",type=int)
    ap.add_argument("--conf-budget",type=int)
    args=ap.parse_args()
    print(json.dumps(execute(args.q,args.cap,args.conf_budget),sort_keys=True),flush=True)

