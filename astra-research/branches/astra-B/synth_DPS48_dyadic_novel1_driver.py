"""Rigorous finite ±1 dyadic rewiring check without a SAT timeout."""
import subprocess,json,time
from pathlib import Path
from synth_DPS48_joint_dyadic_reachability import *
def run():
    t0=time.monotonic();D=[parse(HERE/'sources'/f'201_{p}.slp',16,48)for p in ('L','R')]+[parse(HERE/'201-Pt.slp',16,48)]
    P=[setup(T,1,0)for T in D];rows=[];old=[]
    for h,(W,R,T)in enumerate(P):
        V,_=calc(D[h]);grid=lcm(*(x.denominator for v in V for x in v))*2;ids={v:i for i,v in enumerate(W)}
        H={ids[canon(tuple(int(a*grid)for a in x))[0]]for x in V};old.append(H);assert replay(R,H)[0]==H
        Ed=[(j,i,k)for j,U in enumerate(R)for i,k in U]
        rows.extend([f'{len(W)} {len(Ed)} {len(H)}',' '.join(map(str,sorted(H))),*(' '.join(map(str,q))for q in Ed),*(' '.join(str(i)for i,s,e in g)for g in T)])
    A=subprocess.check_output([str(HERE/'synth_DPS48_dyadic_novel1_exhaustive.run')],input='\n'.join(rows)+'\n',text=True).splitlines()
    out=dict(checked_power_span=1,novel_values=1,linear_budget=200,raw_baseline_gate_counts=[len(v)-16 for v in old],rules=[sum(map(len,r))for _,r,_ in P],signature_buckets=[list(map(int,z.split()[1:]))for z in A[:18]],disposition=A[18],scope='fixed rank48 tensor; exact arbitrary rewirings on the union of original exact node values and at most one alternative dyadic representative over all three legs')
    if A[18].startswith('SOL'):
        choices=[list(map(int,z.split()))for z in A[19:]];stages=[]
        for (W,R,T),H,(extra,q,*dead)in zip(P,old,choices,strict=True):
            S=H-set(dead);assert q==len(dead)
            if extra>=0:S.add(extra)
            V,G=replay(R,S);stages.append((G,[[e for e in w if e[0]in V]for w in T]))
        goals=[]
        for V in zip(*(q[1]for q in stages),strict=True):goals.append(next(Q for Q in product(*V)if sum(h[2]for h in Q)==0))
        Ts=[]
        for i,(V,_)in enumerate(stages):
            N=[('in',j,0)for j in range(16)];ix={j:j for j in range(16)}
            for v,(j,k),o in V:
                ix[v]=len(N);N.append(('sca',ix[j],o[1])if o[0]=='sca'else ('add',(ix[j],F(o[1])),(ix[k],F(o[2]))))
            Ts.append(prune(dict(nin=16,nodes=N,outputs=[(ix[r],F(s))for Q in goals for r,s,e in [Q[i]]])))
        L,R,Pt=Ts;T=transpose(Pt);assert tensor_ok(calc(L)[1],calc(R)[1],calc(T)[1])==[0,0,0]
        ops=[info(x)for x in (L,R,T)];r=sum(sum(q.values())for q in ops);assert r<=200
        for k,t in zip(('L','R','Pt','P'),(L,R,Pt,T),strict=True):(HERE/(f'DPS48-JOINT-NOVEL1-{r}-{k}.slp')).write_text(fmt(t))
        out.update(linear=r,gate_counts=ops)
    out['seconds']=time.monotonic()-t0
    (HERE/'DPS48-JOINT-NOVEL1-EXHAUSTIVE.json').write_text(json.dumps(out,indent=2)+'\n');print(out,flush=True)
if __name__=='__main__':run()
