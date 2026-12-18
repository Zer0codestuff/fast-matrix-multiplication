"""Depth-bounded exact pure-add synthesis with layer-wise sparse reachability."""
from pathlib import Path
import sys,json,time,random
from lazy_gate_sat import candidate_pool,graph,simulate,canon,vec,z3
from slp_tools import parse,calc,fmt,info,prune,transpose,tensor_ok,F

def run(cand_count,depth,max_seconds,seed=1):
 src='201-Pt.slp';D=parse(src,16,48);old,output=calc(D);norm=[canon(vec(y)) for y in old];T=[canon(vec(y)) for y in output]
 I=norm[:16];goal=set(T)-set(I);m0=16+len(goal);V=I+sorted(goal)+sorted(set(norm)-set(I)-goal);P=len(V)
 cover=set(V);q=Path('NEUTRAL-PtA.json')
 if q.is_file():
    for k in json.loads(q.read_text()):
        for v in calc(parse(k['path'],16,48))[0]:
            if any(c.denominator!=1 for c in v):continue
            v=canon(vec(v))
            if v not in cover:cover.add(v);V.append(v)
 N0=len(V)
 extras=candidate_pool(set(V),goal,cand_count)
 for x in extras:
    if x not in cover:cover.add(x);V.append(x)
 N=len(V);R=graph(V);G=set(range(16,m0));I0=set(range(16));All=G|I0;U=[z3.Bool('sel'+str(i)) if i>=m0 else z3.BoolVal(True) for i in range(N)]
 B=P-m0-1;assert B==18
 S=z3.SolverFor('QF_FD');S.set(random_seed=seed,timeout=max_seconds*1000)
 S.add(z3.PbLe([(U[j],1) for j in range(m0,N)],B))
 A=[[z3.BoolVal(i<16) for i in range(N)]];poss=[set(range(16))]
 for t in range(1,depth+1):
    prev=poss[-1];ap=A[-1];target=prev.copy();cache={};actual=[z3.BoolVal(True)]*16
    for j in range(16,N):
        PP=[(u,v) for u,v in R[j] if u in prev and v in prev]
        if not PP:
            actual.append(ap[j]);continue
        target.add(j)
        z=z3.Bool(f'r{t}_{j}');actual.append(z)
        cc=[ap[j]]
        for i,k in PP:
            if i==k:cc.append(ap[i]);continue
            if (i,k) not in cache:cache[i,k]=z3.And(ap[i],ap[k])
            cc.append(cache[i,k]);
        S.add(z==z3.And(U[j],z3.Or(*cc)))
    A.append(actual);poss.append(target)
 for j in G:S.add(A[-1][j])
 # Local support and active-gate constraints strengthen the cardinality relaxation.
 for j in range(m0,N):S.add(z3.Implies(U[j],A[-1][j]))
 print('layered',N,depth,'rules',sum(map(len,R)),'last layer universe',len(poss[-1]),flush=True)
 start=time.monotonic();z=S.check();status=str(z);O=dict(pool=N,neutral_bonus=N0-P,cand_count=cand_count,budget=B,depth=depth,status=status,
   reason=S.reason_unknown(),rules=sum(map(len,R)),seconds=time.monotonic()-start,limit_seconds=max_seconds,seed=seed)
 if z==z3.sat:
    M=S.model();chosen=All|{i for i in range(m0,N) if z3.is_true(M.eval(U[i],model_completion=True))};reached,gates=simulate(R,chosen);assert G<=reached
    L=[('in',i,0) for i in range(16)];ID={i:i for i in range(16)}
    for j,(a,b),(x,y) in gates:
        assert j not in ID;ID[j]=len(L);L.append(('add',(ID[a],F(x)),(ID[b],F(y))))
    lookup={u:i for i,u in enumerate(V)}
    Q=prune(dict(nin=16,nodes=L,outputs=[(ID[lookup[t]],F(1 if t==vec(z) else -1)) for t,z in zip(T,output)]));assert calc(Q)[1]==output
    P0=transpose(Q);A0=parse('sources/201_L.slp',16,48);B0=parse('sources/201_R.slp',16,48);assert tensor_ok(calc(A0)[1],calc(B0)[1],calc(P0)[1])==[0,0,0]
    actual=sum(sum(info(x).values()) for x in (A0,B0,P0));assert actual<=200
    Path('LAYER-IMPROVED-Pt.slp').write_text(fmt(Q));Path('LAYER-IMPROVED-P.slp').write_text(fmt(P0));O.update(total_linear=actual,third_ops=info(P0));print('SUCCESS',actual,flush=True)
 Path(f'LAYER-Pt-{cand_count}-{depth}-{seed}.json').write_text(json.dumps(O,indent=2)+'\n');print(O,flush=True)
if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 120,int(sys.argv[2]) if len(sys.argv)>2 else 16,int(sys.argv[3]) if len(sys.argv)>3 else 65,int(sys.argv[4]) if len(sys.argv)>4 else 3)
