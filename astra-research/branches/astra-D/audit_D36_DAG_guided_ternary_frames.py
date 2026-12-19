"""Choose exact ternary same-factor frames by an explicit compiled signed-DAG objective."""
from pathlib import Path
from collections import defaultdict,Counter
from argparse import ArgumentParser
import random,json
from audit_D36_ternary313_linear_DAG import expand
from audit_D36_reuse_existing_DAG import compile_stage
from binary312_A255_exact_ternary_group_rebase import normalize,support
from binary312_A255_exact_ternary_group_rebase_walk import frames
from verify_tensor import read,check

def targets(T):
 A=[list(v)for v in zip(*T,strict=True)]
 return [[list(w)for w in A[0]],[list(w)for w in A[1]],[list(w)for w in zip(*A[2],strict=True)]]
def cost(D):return sum(u['additions']for u in D)
def support_cost(T):return sum(support(v)for t in T for v in t)-689
def run(opt):
 P=Path(opt.input);J=json.loads(P.read_text());Z=[]
 for i,z in enumerate(J['schemes']):
    if opt.select is not None and i not in opt.select:continue
    p=Path(z['source'])
    if not p.exists():p=P.parent/p
    A=json.loads(p.read_text());T=[tuple(tuple(r)for r in t)for t in zip(*(A[k]for k in 'uvw'),strict=True)];S=z['stages'];R=targets(T)
    assert all(expand(d)==q for d,q in zip(S,R,strict=True))
    H=[];seen=set()
    for r in range(opt.rounds):
      best=None;V=[];start=cost(S);n=0;wins=0
      for h in range(3):
         G=defaultdict(list)
         for j,t in enumerate(T):G[normalize(t[h])[0]].append(j)
         for I in G.values():
            if not 2<=len(I)<=5:continue
            base=tuple(T[j]for j in I);P=frames(base,h)
            if P==('possible rational reduction',): print('CANDIDATE RANK',h,I,flush=True);return
            canonical=lambda Q:sorted(tuple(normalize(v)[0]for v in t)for t in Q)
            ref=canonical(base)
            for gain,Q in P:
              if canonical(Q)==ref:continue
              K=tuple(I),Q
              if K in seen:continue
              n+=1;V0=T.copy()
              for j,v in zip(I,Q,strict=True):V0[j]=v
              J0=targets(V0);new=[]
              for d,Q0,R0 in zip(S,J0,R,strict=True):
                if Q0==R0:new.append(d)
                else:new.append(min((compile_stage(d,Q0,s)for s in range(opt.trials)),key=lambda q:q['additions']))
              y=cost(new);sc=(y,support_cost(V0))
              if y<start:wins+=1
              if best is None or sc<best[0]:best=(sc,new,V0,h,I,K)
      print(i,r,'candidates',n,'wins',wins,'cost',start,'best',best[0]if best else None,flush=True)
      if best is None:break
      sc,S0,T0,h,I,K=best
      if sc>=(start,support_cost(T)):break
      seen.add(K);S,T,R=S0,T0,targets(T0)
      H.append(dict(fixed_axis=h,slots=I,addition_gates=sc[0],raw=sc[1]))
    A0={k:list(u)for k,u in zip('uvw',zip(*T,strict=True),strict=True)};A0.update(n=A['n'],m=A['m'])
    op=Path(opt.output);p0=op.with_name(op.stem+f'_scheme{i}_adds{cost(S)}.json')
    p0.write_text(json.dumps(A0,separators=(',',':'))+'\n')
    shape,E,_,_,sha=read(p0);v=check(shape,E,'ZT');assert v['active_products']==313 and v['violations']==0
    q=dict(source=str(p0),source_sha256=sha,multiplications=313,stages=S,record=H,naive_direct_additions=v['naive_additions_total'],linear_additions=sum(s['additions']for s in S))
    print(i,[d['additions']for d in S],q['linear_additions'],p0.name,sha,flush=True);Z.append(q)
 Path(opt.output).write_text(json.dumps(dict(model=J['model'],source_dag=Path(opt.input).name,schemes=Z),indent=2)+'\n')

if __name__=='__main__':
 P=ArgumentParser();P.add_argument('input');P.add_argument('output');P.add_argument('--rounds',type=int,default=5);P.add_argument('--trials',type=int,default=2);P.add_argument('--select',type=int,nargs='+');run(P.parse_args())
