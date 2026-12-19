"""Finite rank-48 resynthesis: rewire all three evaluated maps and share output scales."""
from itertools import product,combinations
from fractions import Fraction as F
from collections import defaultdict
from pathlib import Path
from math import gcd,lcm
from functools import reduce
import json,time,sys,z3
from slp_tools import parse,prune,transpose,fmt,calc,info,tensor_ok
HERE=Path(__file__).resolve().parent

def canon(V):
    s=-1 if next((a for a in V if a),0)<0 else 1
    return (V if s>0 else tuple(-a for a in V)),s

def prim(V):return tuple(v//reduce(gcd,V)for v in V)

def setup(D,span,extra):
    V,O=calc(D);d0=lcm(*(x.denominator for v in V for x in v));grid=d0*2**span
    def val(v,e=0):
        q=tuple(a*grid*F(2)**e for a in v);assert all(x.denominator==1 for x in q)
        return canon(tuple(int(a)for a in q))
    W=[val(v)[0]for v in V[:16]];seen=set(W)
    for v in V:
        for e in range(-span,span+1):
            q=val(v,e)[0]
            if q not in seen:W.append(q);seen.add(q)
    if extra:
        goal={val(v,e)[0]for v in O for e in range(-span,span+1)};X=defaultdict(set);n=len(W)
        for i,j in combinations(range(n),2):
            u,v=W[i],W[j]
            for f in (-1,1):
                q=canon(tuple(a+f*b for a,b in zip(u,v)))[0]
                if not any(q)or q in seen:continue
                if max(map(abs,q))>4*grid:continue
                X[q].update((i,j))
        def score(q):
            seed=len(X[q]);use=0
            # Every goal-use score is independent of future SAT completion.
            for u in W:
                use+=(canon(tuple(a+b for a,b in zip(q,u)))[0]in goal)
                use+=(canon(tuple(a-b for a,b in zip(q,u)))[0]in goal)
            return (-use,-seed,sum(bool(a)for a in q),sum(abs(a)for a in q),q)
        P=sorted(X,key=lambda q:(-len(X[q]),sum(bool(a)for a in q),sum(abs(a)for a in q),q))[:max(200,2*extra)]
        W.extend(sorted(P,key=score)[:extra]);seen=set(W)
    ids={q:i for i,q in enumerate(W)};assert len(ids)==len(W)
    rules=[{}for _ in W];n=len(W)
    for i,j in combinations(range(n),2):
        u,v=W[i],W[j]
        for f in (-1,1):
            q,s=canon(tuple(a+f*b for a,b in zip(u,v)));k=ids.get(q)
            if k is None or k<16 or k in (i,j):continue
            rules[k][i,j]=('add',s,f*s)
    rays=defaultdict(list)
    for i,w in enumerate(W):rays[prim(w)].append(i)
    for U in rays.values():
        for i,j in product(U,repeat=2):
            if i==j or j<16:continue
            a=next(c for c in W[i]if c);b=next(c for c in W[j]if c);rules[j][i,i]=('sca',F(b,a))
    loc=[[(*val(o,e),e)for e in range(-span,span+1)]for o in O]
    targets=[[(ids[q],s,e)for q,s,e in z]for z in loc]
    return W,rules,targets

def replay(rules,sel):
    have=set(range(16));gates=[]
    while True:
        g0=len(gates)
        for k in sorted(sel-have):
            for par,op in rules[k].items():
                if have.issuperset(par):
                    gates.append((k,par,op));have.add(k);break
        if len(gates)==g0:return have,gates

def scc(V,R):
    have=set();order=[];V=set(V);A={u:set()for u in V};P={u:set()for u in V}
    for v in V:
        for i in R[v]:
            for u in i:
                if u in V:A[v].add(u);P[u].add(v)
    def visit(u,N,out):
        have.add(u)
        for v in sorted(N[u]):
            if v not in have:visit(v,N,out)
        out.append(u)
    for v in sorted(V):
        if v not in have:visit(v,A,order)
    have.clear();C=[]
    for v in reversed(order):
        if v not in have:
            members=[];visit(v,P,members);C.append(set(members))
    return C

def run(total,span,extra,seconds,seed=1,novel=-1,ordered=0):
    t0=time.monotonic();D=[parse(HERE/'sources'/f'201_{p}.slp',16,48)for p in ('L','R')]+[parse(HERE/'201-Pt.slp',16,48)]
    P=[setup(T,span,extra)for T in D];S=z3.SolverFor('QF_FD');S.set(random_seed=seed);B=[];G=[];baseline_lists=[]
    for h,(W,R,T)in enumerate(P):
        U=[z3.BoolVal(True)for _ in range(16)]+[z3.Bool(f'v{h}_{i}')for i in range(16,len(W))];B.append(U)
        V,_=calc(D[h]);grid=lcm(*(x.denominator for v in V for x in v))*2**span;ids={v:i for i,v in enumerate(W)}
        baseline={ids[canon(tuple(int(a*grid)for a in x))[0]]for x in V}
        assert replay(R,baseline)[0]==baseline and all(q[span][0]in baseline for q in T)
        baseline_lists.append(baseline)
        if ordered:depth=[z3.BitVecVal(0,8)if i<16 else z3.BitVec(f'd{h}_{i}',8) for i in range(len(W))]
        receivers=defaultdict(set)
        for k,r in enumerate(R):
            if k<16:continue
            if ordered:S.add(z3.Implies(U[k],z3.Or(*(z3.And(U[i],U[j],z3.ULT(depth[i],depth[k]),z3.ULT(depth[j],depth[k]))for i,j in r))))
            else:S.add(z3.Implies(U[k],z3.Or(*(z3.And(U[i],U[j])for i,j in r))))
            for i,j in r:
                if i>=16:receivers[i].add((k,j))
                if j>=16:receivers[j].add((k,i))
        X=[];targetuses=defaultdict(list)
        for i,Q in enumerate(T):
            z=[z3.Bool(f'o{h}_{i}_{j}')for j in range(len(Q))];S.add(z3.PbEq([(v,1)for v in z],1))
            for q,(k,s,e) in zip(z,Q,strict=True):S.add(z3.Implies(q,U[k]));targetuses[k].append(q)
            X.append(z)
        G.append(X)
        for k in range(16,len(W)):
            S.add(z3.Implies(U[k],z3.Or(*targetuses[k],*(z3.And(U[i],U[j])for i,j in receivers[k]))))
    for i,(V1,V2,V3)in enumerate(zip(*G,strict=True)):
        for (u,a),(v,b),(w,c)in product(enumerate(V1,-span),enumerate(V2,-span),enumerate(V3,-span)):
            if u+v+w:S.add(z3.Or(z3.Not(a),z3.Not(b),z3.Not(c)))
    S.add(z3.PbLe([(v,1)for U in B for v in U[16:]],total-32))
    if novel>=0:S.add(z3.PbLe([(v,1)for U,H in zip(B,baseline_lists,strict=True)for j,v in enumerate(U)if j not in H],novel))
    keys=dict(novel_nodes_cap=novel,explicit_bitvector_order=bool(ordered),baseline_live=[len(r)-16 for r in baseline_lists],total_budget=total,exponent_span=span,extra_values_per_leg=extra,seed=seed,universe=[len(W)for W,R,T in P],rules=[sum(map(len,R))for W,R,T in P],scope='arbitrary exact rewiring and coupled free dyadic output gauges on the finite palette; general Q rank48 arithmetic not bounded')
    print(keys,flush=True)
    tag=f'DPS48-JOINT-DYADIC-{total}-span{span}-extra{extra}-seed{seed}'+(f'-novel{novel}'if novel>=0 else '')+('-ordered'if ordered else '');t1=time.monotonic();end=t1+seconds;cuts=set();loops=0;rc='elapsed';ops=None
    def safe_cut(h,S0,R,U0):
        k=(h,tuple(sorted(S0)))
        if k in cuts:return
        cuts.add(k);edges=set()
        for v in S0:
            for i,j in R[v]:
                if i not in S0 and j not in S0:edges.add((v,i,j))
        S.add(z3.Implies(z3.Or(*(U0[v]for v in S0)),z3.Or(*(z3.And(U0[v],U0[i],U0[j])for v,i,j in sorted(edges)))))
    while time.monotonic()<end:
        S.set(timeout=max(1,int(1000*(end-time.monotonic()))))
        rc=str(status:=S.check())
        if status!=z3.sat:break
        M=S.model();yes=lambda z:z3.is_true(M.eval(z,model_completion=True));loops+=1
        stages=[];valid=True
        for h,((W,R,T),U,Q)in enumerate(zip(P,B,G,strict=True)):
            sel={i for i,b in enumerate(U)if yes(b)};act,seq=replay(R,sel);missing=sel-act
            if missing:
                valid=False;safe_cut(h,missing,R,U)
                for C in scc(missing,R):
                    if len(C)<len(missing):safe_cut(h,C,R,U)
            stages.append(seq)
        if not valid:
            if loops%20==0:print('models',loops,'cuts',len(cuts),'sec',round(time.monotonic()-t1,1),flush=True)
            continue
        Ts=[];exp=[]
        for h,((W,R,T),Q,seq)in enumerate(zip(P,G,stages,strict=True)):
            N=[('in',i,0)for i in range(16)];ix={i:i for i in range(16)}
            for k,(i,j),op in seq:
                ix[k]=len(N)
                N.append(('sca',ix[i],op[1])if op[0]=='sca'else ('add',(ix[i],F(op[1])),(ix[j],F(op[2]))))
            choices=[next(x for x,b in zip(V,Z,strict=True)if yes(b))for V,Z in zip(T,Q,strict=True)]
            e=[v[2]for v in choices];Y=prune(dict(nin=16,nodes=N,outputs=[(ix[i],F(s))for i,s,c in choices]));exp.append(e)
            assert calc(Y)[1]==[tuple(x*F(2)**c for x in z)for z,c in zip(calc(D[h])[1],e,strict=True)]
            Ts.append(Y)
        assert all(sum(e)==0 for e in zip(*exp,strict=True))
        L,R,Pt=Ts;T=transpose(Pt);assert tensor_ok(calc(L)[1],calc(R)[1],calc(T)[1])==[0,0,0]
        ops=[info(x)for x in (L,R,T)];r=sum(sum(q.values())for q in ops);assert r<=total
        for k,t in zip(('L','R','Pt','P'),(L,R,Pt,T),strict=True):(HERE/(tag+'-'+k+'.slp')).write_text(fmt(t))
        keys.update(linear=r,gate_counts=ops,output_exponents=exp);break
    if rc=='sat'and ops is None:rc='unknown (reachability search budget exhausted)'
    keys.update(status=rc,verified=ops is not None,elapsed=time.monotonic()-t0,search_seconds=seconds,models=loops,lazy_cuts=len(cuts))
    (HERE/(tag+'.json')).write_text(json.dumps(keys,indent=2)+'\n');print({k:v for k,v in keys.items()if k!='output_exponents'},flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
