"""Finite two-novel extension, exploiting independent per-leg one-novel certificates."""
from synth_DPS48_joint_dyadic_reachability import *
import subprocess
def run():
    t0=time.monotonic();D=[parse(HERE/'sources'/f'201_{p}.slp',16,48)for p in ('L','R')]+[parse(HERE/'201-Pt.slp',16,48)]
    P=[setup(T,1,0)for T in D];rows=[];old=[]
    J=json.loads((HERE/'DPS48-JOINT-NOVEL1-EXHAUSTIVE.json').read_text())
    assert J['disposition'].startswith('NONE')
    assert all(n==0 for h,a,r,n in J['signature_buckets']if (r,a)in ((1,0),(2,1)))
    for h,(W,R,T)in enumerate(P):
        V,_=calc(D[h]);grid=lcm(*(x.denominator for v in V for x in v))*2;ids={v:i for i,v in enumerate(W)}
        H={ids[canon(tuple(int(a*grid)for a in x))[0]]for x in V};old.append(H);assert replay(R,H)[0]==H
        Ed=[(j,i,k)for j,U in enumerate(R)for i,k in U]
        rows.extend([f'{len(W)} {len(Ed)} {len(H)}',' '.join(map(str,sorted(H))),*(' '.join(map(str,q))for q in Ed),*(' '.join(str(i)for i,s,e in g)for g in T)])
    A=subprocess.check_output([str(HERE/'synth_DPS48_dyadic_novel2_exhaustive.run')],input='\n'.join(rows)+'\n',text=True).splitlines()
    out=dict(checked_power_span=1,novel_values=2,linear_budget=200,modes=A,scope='same fixed rank48 finite palette. Separate-leg novel values cannot cover three removals by the previous independent per-leg replay; all same-leg pairs covered with exact reachability and complementary output exponent compatibility')
    if A[-1].startswith('SOL'):
        h,x,y,a,b,c=map(int,A[-1].split()[1:]);stages=[]
        for i,((W,R,T),H) in enumerate(zip(P,old,strict=True)):
            S=((H-{a,b,c})|{x,y})if i==h else H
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
        for k,t in zip(('L','R','Pt','P'),(L,R,Pt,T),strict=True):(HERE/(f'DPS48-JOINT-NOVEL2-{r}-{k}.slp')).write_text(fmt(t))
        out.update(linear=r,gate_counts=ops)
    out['seconds']=time.monotonic()-t0
    (HERE/'DPS48-JOINT-NOVEL2-EXHAUSTIVE.json').write_text(json.dumps(out,indent=2)+'\n');print(out,flush=True)
if __name__=='__main__':run()
