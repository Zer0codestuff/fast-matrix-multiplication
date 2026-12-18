"""Bounded exact simultaneous gauge optimization with PB-SAT.

Each chosen node either keeps its gauge or multiplies it by q. Other nodes are
fixed. Each charged Boolean is one distinct cached scale, leaf scale, or term
weight. A timeout is not a bound for unrestricted rational gauges.
"""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product
import sys,json,time,random
from pathlib import Path
sys.path.insert(0,str(Path('_deps').resolve()))
import z3
from rectangular_cse import load

def run(shape,prefix,q,budget,seed,seconds):
 cfile=Path(f'{prefix}-{shape}.json');D=json.loads(cfile.read_text());dims,r,Fs,W,src=load(shape)
 prev=[next(o for o in reversed(X['gauge_options']) if o['tag']==tag) for X,tag in zip(D['slots'],D['choices'],strict=True)]
 g={(t,i):F(v) for t,V in enumerate(prev) for i,v in V['gauges']}; edges=[]; leaves=[];terms=[];links=defaultdict(set);score=Counter();base=0;A=sum(o['additions'] for o in prev)
 for t,X in enumerate(D['slots']):
    E=X['physical_entry_circuit']['data'];base+=E['scalars']
    for i,rec in X['trace_nodes']:
        u=(t,i)
        if rec is None:
            leaves.append(u)
            if g[u]*q==1:score[u]+=1
            continue
        R=rec if isinstance(rec[0],list) else zip(rec[::2],rec[1::2]);
        for j,c in R:
            v=(t,j);z=abs(F(c))*g[u]/g[v];edges.append((v,u,z))
            if z==q:score[v]+=1
            if z*q==1:score[u]+=1
            if z==1:links[u].add(v);links[v].add(u)
 for k in range(r):
    Q=tuple((t,X['normalized_output_ids'][k]) for t,X in enumerate(D['slots']))
    z=abs(W[k])
    for t,X in enumerate(D['slots']):z/=F(prev[t]['output_gauges'][k])
    terms.append((Q,z))
    if z==1:
        for k in Q:links[k].update(i for i in Q if i!=k)
    if z in (q,q*q,q*q*q):
        for k in Q:score[k]+=1
 rng=random.Random(seed)
 R=list(score);rng.shuffle(R);R.sort(key=lambda i:score[i],reverse=True)
 pool=set();depth=0
 for limit in [budget//3,2*budget//3,budget]:
    if not pool:pool.update(R[:limit]);continue
    cand=list({j for i in pool for j in links[i] if j not in pool});rng.shuffle(cand);cand.sort(key=lambda i:sum(j in pool for j in links[i])+score[i],reverse=True)
    pool.update(cand[:max(0,limit-len(pool))])
 C={key:z3.Bool(f'd{t}_{i}') for key in sorted(pool) for t,i in [key]};rules=defaultdict(list);always=set();initial=set()
 def emit(key,vs,options):
    for bits,needed,k in options:
        if not needed:continue
        label=key,k
        if not any(bits):initial.add(label)
        if label in always:continue
        if not vs:always.add(label);rules.pop(label,None)
        else:rules[label].append(z3.And(*(v if b else z3.Not(v) for v,b in zip(vs,bits))))
 def patterns(V):
    keys=sorted({x for x in V if x in C});B=[C[x] for x in keys]
    return B,[(bits,dict(zip(keys,bits))) for bits in product((False,True),repeat=len(keys))]
 for u,v,h in edges:
    B,ops=patterns((u,v));R=[]
    for bits,x in ops:
       z=h*q**(int(x.get(v,False))-int(x.get(u,False)));R.append((bits,z!=1,z))
    emit(('edge',u),B,R)
 for u in leaves:
    B,ops=patterns((u,));emit(('leaf',u),B,[(bits,g[u]*q**int(x.get(u,False))!=1,F(1)) for bits,x in ops])
 for j,(Q,w) in enumerate(terms):
    B,ops=patterns(Q);emit(('term',j),B,[(bits,w!=q**sum(x.get(i,False) for i in Q),F(1)) for bits,x in ops])
 assert A+base+len(initial)==D['best_linear_mix'],(A,base,len(initial),D['best_linear_mix'])
 U=z3.SolverFor("QF_FD");tracked={};const=0
 for k,cond in rules.items():
    z=z3.simplify(z3.Or(*cond))
    if z3.is_true(z):const+=1
    elif not z3.is_false(z):
        key=z.sexpr();n=tracked.get(key,(None,0))[1]+1;tracked[key]=(z,n)
 tracked=list(tracked.values())
 always_count=len(always)+const;best=D['best_linear_mix'];code=None;rounds=[];till=time.monotonic()+seconds
 print('pool',len(C),'bool cost',len(tracked),'always',always_count,'original',best,flush=True)
 while time.monotonic()<till and best>A+base+always_count:
    U.set(timeout=int(1000*max(0.01,till-time.monotonic())))
    U.add(z3.PbLe(tracked,best-A-base-always_count-1));x=U.check()
    if x!=z3.sat:
        rounds.append((str(x),best));break
    M=U.model();ee=[i for i,v in C.items() if z3.is_true(M.eval(v,model_completion=True))]
    b=A+base+always_count+sum(n for v,n in tracked if z3.is_true(M.eval(v,model_completion=True)))
    assert b<best;best=b;code=ee;rounds.append(('sat',best));print(rounds[-1],len(ee),flush=True)
 tag=f'SAT{q.numerator}-{q.denominator}-{budget}-{seed}'
 Path(f'{tag}-{prefix}-{shape}-log.json').write_text(json.dumps(dict(certificate=cfile.name,limit_s=seconds,pool=len(pool),original=D['best_linear_mix'],final=best,rounds=rounds),indent=2)+'\n')
 if code is None:return
 changed=set(code)
 for u in changed:g[u]*=q
 term=0
 for Q,w in terms:term+=int(w!=q**sum(i in changed for i in Q))
 cache=[set(),set(),set()]
 for u,v,h in edges:
    z=h*q**(int(v in changed)-int(u in changed));
    if z!=1:cache[u[0]].add((u,z))
 L=[sum(g[u]!=1 for u in leaves if u[0]==t) for t in range(3)]
 for t,X in enumerate(D['slots']):
    E=X['physical_entry_circuit']['data'];op=dict(tag=tag,additions=prev[t]['additions'],scalars=E['scalars']+len(cache[t])+L[t],
      gauges=[(i,str(g[t,i])) for i,x in prev[t]['gauges']],output_gauges=[str(F(v)*q**int((t,i) in changed)) for i,v in zip(X['normalized_output_ids'],prev[t]['output_gauges'],strict=True)])
    X['gauge_options'].append(op)
 D.update(choices=[tag]*3,adjusted_weight_count=term,best_linear_mix=best);assert A+term+sum(X['gauge_options'][-1]['scalars'] for X in D['slots'])==best
 out=Path(f'{tag}-{prefix}-{shape}.json');out.write_text(json.dumps(D,separators=(',',':'))+'\n');print(out)
if __name__=='__main__':run(sys.argv[1],sys.argv[2],F(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]),int(sys.argv[6]))
