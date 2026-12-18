"""Finite pure-add circuit synthesis with lazy exact reachability cuts."""
from collections import defaultdict,deque,Counter
from pathlib import Path
from itertools import product
import sys,json,time,random
from slp_tools import parse,calc,fmt,info,prune,transpose,tensor_ok,F
sys.path.insert(0,str(Path('_deps').resolve()))
import z3

def canon(v):z=tuple(v);return tuple(-a for a in z) if next((a for a in z if a),0)<0 else z

def vec(y):
 assert all(a.denominator==1 for a in y);return tuple(int(a) for a in y)

def candidate_pool(S,goal,cap):
 z={};uses=defaultdict(set)
 for t in S:
    for i,c in enumerate(t):
        if c and c!=1 and c!=-1:break
    for u in S:
        h1=canon(a+b for a,b in zip(t,u));h2=canon(a-b for a,b in zip(t,u))
        for h in (h1,h2):
            if any(h) and h not in S:uses[h].add(t)
 score=lambda v:(-len(uses[v]&goal),-len(uses[v]),sum(x!=0 for x in v),sum(abs(x) for x in v),v)
 return sorted(uses,key=score)[:cap]

def graph(V):
 D={u:i for i,u in enumerate(V)};R=[];N=len(V)
 for j,t in enumerate(V):
    g={}
    if j<16:R.append({});continue
    for i,u in enumerate(V):
       if i==j:continue
       for s in (1,-1):
          z=tuple(a-s*b for a,b in zip(t,u));zc=canon(z);k=D.get(zc)
          if k is None or k==j:continue
          sg=1 if z==zc else -1
          if i<=k:g[i,k]=(s,sg)
          else:g[k,i]=(sg,s)
    R.append(g)
 return R

def simulate(R,chosen):
 reached=set(range(16));gates=[]
 p=1
 while p:
    p=0
    for j in sorted(chosen-reached):
        for m,q in R[j].items():
            if m[0] in reached and m[1] in reached:
                gates.append((j,m,q));reached.add(j);p+=1;break
 return reached,gates

def run(cand_count,seconds,seed=1):
 src='201-Pt.slp';D=parse(src,16,48);old,output=calc(D);norm=[canon(vec(y)) for y in old];T=[canon(vec(y)) for y in output]
 I=norm[:16];goal=set(T)-set(I);m0=16+len(goal);V=I+sorted(goal)+sorted(set(norm)-set(I)-goal);P=len(V)
 # Union the verified neutral frontier; choose extra candidates by target usefulness.
 covers=set(V)
 p=Path('NEUTRAL-PtA.json')
 if p.is_file():
    for k in json.loads(p.read_text()):
        for v in calc(parse(k['path'],16,48))[0]:
            if any(c.denominator!=1 for c in v):continue
            v=canon(vec(v))
            if v not in covers:covers.add(v);V.append(v)
 N0=len(V)
 for x in candidate_pool(set(V),goal,cand_count):
    if x not in covers:covers.add(x);V.append(x)
 N=len(V);R=graph(V);G=set(range(16,m0));I0=set(range(16));All=G|I0;U=[z3.Bool('h'+str(i)) if i>=m0 else z3.BoolVal(True) for i in range(N)]
 B=P-m0-1;assert B==18
 S=z3.SolverFor('QF_FD');S.set(random_seed=seed)
 S.add(z3.PbLe([(U[j],1) for j in range(m0,N)],B))
 def term(m):return z3.And(*(U[i] for i in m))
 Ex={(j,i,k):z3.simplify(z3.And(U[j],U[i],U[k])) for j in range(16,N) for i,k in R[j]}
 for j in range(16,N):S.add(z3.Implies(U[j],z3.Or(*(term(x) for x in R[j]))))
 # A selected helper can be made useful in the chosen circuit. Only enforce a necessary local use condition.
 uses=defaultdict(list)
 for (j,a,b),f in Ex.items():
    if a>=m0:uses[a].append(f)
    if b>=m0 and b!=a:uses[b].append(f)
 for j in range(m0,N):S.add(z3.Implies(U[j],z3.Or(*uses[j])))
 start=time.monotonic();steps=0;least=N;seen_clauses=set();last=0;status='unknown';out=dict(extra_candidates=cand_count,pool=N,old_only=P,neutral_bonus=N0-P,budget=B,rules=len(Ex),cap_seconds=seconds,seed=seed)
 print('pool',N,'rules',len(Ex),'old',P,'budget',B,flush=True)
 def export(rt,gates):
    L=[('in',i,0) for i in range(16)];ID={i:i for i in range(16)}
    for j,(a,b),(x,y) in gates:
        assert j not in ID;ID[j]=len(L);L.append(('add',(ID[a],F(x)),(ID[b],F(y))))
    lookup={u:i for i,u in enumerate(V)}
    Q=prune(dict(nin=16,nodes=L,outputs=[(ID[lookup[t]],F(1 if t==vec(z) else -1)) for t,z in zip(T,output)]));assert calc(Q)[1]==output
    P0=transpose(Q);A=parse('sources/201_L.slp',16,48);B0=parse('sources/201_R.slp',16,48);assert tensor_ok(calc(A)[1],calc(B0)[1],calc(P0)[1])==[0,0,0]
    actual=sum(sum(info(x).values()) for x in (A,B0,P0));assert actual<=200
    Path('LAZY-IMPROVED-Pt.slp').write_text(fmt(Q));Path('LAZY-IMPROVED-P.slp').write_text(fmt(P0));out.update(total_linear=actual,third_ops=info(P0));print('SUCCESS',actual,flush=True)
 while time.monotonic()-start<seconds:
    ms=max(5,int(1000*(seconds-(time.monotonic()-start))));S.set(timeout=ms);state=S.check()
    if state!=z3.sat:status=str(state);out['reason_unknown']=S.reason_unknown();break
    M=S.model();selected=All|{i for i in range(m0,N) if z3.is_true(M.eval(U[i],model_completion=True))};reached,gates=simulate(R,selected);steps+=1
    unmet=G-reached;bad=selected-reached
    if not unmet:status='sat-with-exact-circuit';export(reached,gates);break
    least=min(least,len(unmet));
    # Global frontier cut: any new derivation must first leave this reachable set.
    frontier=tuple(j for j in range(m0,N) if j not in reached and any(i in reached and k in reached for i,k in R[j]))
    S.add(z3.Or(*(U[j] for j in frontier)))
    # Refine with per-goal loop cuts. They need no acyclicity order variables.
    local_n=0
    for wanted in sorted(unmet,key=lambda i:len(R[i]))[:14]:
        group={wanted};todo=deque([wanted])
        while todo:
            j=todo.popleft()
            for i,k in R[j]:
                if i not in selected or k not in selected:continue
                if i in group or k in group:continue
                cand=sorted({i,k}&bad,key=lambda x:(x not in G,len(R[x]),x))
                assert cand
                u=cand[0];group.add(u);todo.append(u)
        q=frozenset(group)
        if q in seen_clauses:continue
        seen_clauses.add(q);local_n+=1;a=[]
        for j in sorted(group):
            for i,k in R[j]:
                if i not in group and k not in group:a.append(Ex[j,i,k])
        S.add(z3.Or(*a))
    if steps%50==1:print('models',steps,'unmet',len(unmet),'best',least,'cuts',len(seen_clauses),'seconds',round(time.monotonic()-start,1),flush=True)
 out.update(status=status,models=steps,least_unreached_targets=least,loop_cuts=len(seen_clauses),elapsed=time.monotonic()-start)
 Path(f'LAZY-Pt-{cand_count}-{seconds}-{seed}.json').write_text(json.dumps(out,indent=2)+'\n');print(out,flush=True)
if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 180,int(sys.argv[2]) if len(sys.argv)>2 else 90,int(sys.argv[3]) if len(sys.argv)>3 else 1)
