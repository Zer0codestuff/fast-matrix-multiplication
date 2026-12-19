"""Re-optimize signed additive DAGs in the dual orientation and transpose them back."""
from collections import Counter
import json,random
from pathlib import Path
from argparse import ArgumentParser
from audit_D36_ternary313_linear_DAG import expand
from audit_D36_DAG_output_reassign import one as outputs
from audit_D36_DAG_acyclic_rewire import one as acyclic
from audit_D36_DAG_extended_bridges import one as bridges
from verify_tensor import read,check

def transpose(S,seed):
 n=S['source_inputs'];old=S['gates_signed_binary_adds'];m=len(S['outputs_signed_refs']);K=[[]for _ in range(n+len(old)+1)];G=[];R=random.Random(seed)
 def put(a,b):
    if not a:return b
    if not b:return a
    if a==-b:return 0
    G.append((a,b));return m+len(G)
 def summarize(v):
    c=Counter()
    for i in v:
       if i:c[abs(i)]+=1 if i>0 else -1
    Q=[s*(1 if u>0 else -1)for s,u in c.items()for _ in range(abs(u))]
    if not Q:return 0
    R.shuffle(Q)
    while len(Q)>1:
       W=[put(a,b)for a,b in zip(Q[::2],Q[1::2])]
       if len(Q)%2:W.append(Q[-1])
       Q=W
    return Q[0]
 for i,u in enumerate(S['outputs_signed_refs'],1):
    if u:K[abs(u)].append(i if u>0 else -i)
 for j,(a,b)in enumerate(reversed(old)):
    z=summarize(K[n+len(old)-j])
    if not z:continue
    for u in (a,b):
       if u:K[abs(u)].append(z if u>0 else -z)
 P=[summarize(K[i])for i in range(1,n+1)]
 return dict(stage=S['stage'],method='exact signed DAG transposition',source_inputs=m,additions=len(G),gates_signed_binary_adds=G,outputs_signed_refs=P)

def one(S,T,opt):
 TD=[list(r)for r in zip(*T,strict=True)];best=S;report=[]
 for seed in range(opt.trials):
    D0=transpose(S,305791+seed);assert expand(D0)==TD
    A=outputs(D0,TD,opt.seeds,8)
    B=acyclic(A,TD,opt.seeds,8)
    C=bridges(B,TD,opt.rounds)
    out=transpose(C,305791+seed);assert expand(out)==T
    # In the original orientation, retention can improve under equivalent aliases.
    D=outputs(out,T,opt.seeds,8);assert expand(D)==T
    report.append([seed,D0['additions'],A['additions'],B['additions'],C['additions'],out['additions'],D['additions']])
    if D['additions']<best['additions']:best=D
 return best,report

def run(opt):
 P=Path(opt.input);D=json.loads(P.read_text());Z=[]
 for i,z in enumerate(D['schemes']):
    if opt.select is not None and i not in opt.select:continue
    p=Path(z['source'])
    if not p.exists():p=P.parent/p
    A=json.loads(p.read_text());S=[];H=[]
    for j,(S0,R) in enumerate(zip(z['stages'],(A['u'],A['v'],[list(t)for t in zip(*A['w'],strict=True)]),strict=True)):
       u,v=one(S0,R,opt);S.append(u);H.append(v);print(i,j,S0['additions'],u['additions'],v,flush=True)
    shape,T,_,_,sha=read(p);v=check(shape,T,'ZT');assert v['active_products']==313 and v['violations']==0
    q=dict(source=str(p),source_sha256=sha,multiplications=313,stages=S,record=H,naive_direct_additions=v['naive_additions_total'],linear_additions=sum(s['additions']for s in S))
    print(i,[d['additions']for d in S],q['linear_additions'],p.name,sha,flush=True);Z.append(q)
 Path(opt.output).write_text(json.dumps(dict(model=D['model'],source_dag=P.name,schemes=Z),indent=2)+'\n')

if __name__=='__main__':
 P=ArgumentParser();P.add_argument('input');P.add_argument('output');P.add_argument('--trials',type=int,default=1);P.add_argument('--seeds',type=int,default=32);P.add_argument('--rounds',type=int,default=8);P.add_argument('--select',type=int,nargs='+');run(P.parse_args())
