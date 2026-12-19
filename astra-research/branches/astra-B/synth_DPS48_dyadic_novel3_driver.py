"""Finite two+one and same-leg three novel DPS48 rewiring without solver timeout."""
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
    S='\n'.join(rows)+'\n';cmd=[str(HERE/'synth_DPS48_dyadic_novel3_exhaustive.run')]
    Z=subprocess.check_output([*cmd,'two-unrestricted'],input=S,text=True).splitlines();print('two unrestricted',Z,flush=True)
    Q=subprocess.Popen(cmd,stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True);Q.stdin.write(S);Q.stdin.close();A=[]
    for line in Q.stdout:A.append(line.rstrip());print(line.rstrip(),flush=True)
    assert Q.wait()==0
    out=dict(checked_power_span=1,novel_values=3,linear_budget=200,modes=A,unrestricted_two_novel=Z,scope='same fixed rank48 finite palette. Three separate novelties cannot cover four removals by previous independent per-leg replay; a two-plus-one distribution cannot when unrestricted two-novel results are NONE. Same-leg triples covered with exact reachability and complementary output exponent compatibility')
    if A[-1].startswith('SOL'):
        h,x,y,z,*dead=map(int,A[-1].split()[1:]);assert len(dead)==4
        stage=[]
        for i,((W,R,T),H) in enumerate(zip(P,old,strict=True)):
            S=((H-set(dead))|{x,y,z})if i==h else H
            V,G=replay(R,S);stage.append((G,[[e for e in w if e[0]in V]for w in T]))
        goals=[]
        for V in zip(*(q[1]for q in stage),strict=True):goals.append(next(Q0 for Q0 in product(*V)if sum(h0[2]for h0 in Q0)==0))
        Ts=[]
        for i,(V,_)in enumerate(stage):
            N=[('in',j,0)for j in range(16)];ix={j:j for j in range(16)}
            for v,(j,k),o in V:
                ix[v]=len(N);N.append(('sca',ix[j],o[1])if o[0]=='sca'else ('add',(ix[j],F(o[1])),(ix[k],F(o[2]))))
            Ts.append(prune(dict(nin=16,nodes=N,outputs=[(ix[r],F(s))for Q0 in goals for r,s,e in [Q0[i]]])))
        L,R,Pt=Ts;T=transpose(Pt);assert tensor_ok(calc(L)[1],calc(R)[1],calc(T)[1])==[0,0,0]
        ops=[info(x)for x in (L,R,T)];r=sum(sum(q.values())for q in ops);assert r<=200
        for k,t in zip(('L','R','Pt','P'),(L,R,Pt,T),strict=True):(HERE/(f'DPS48-JOINT-NOVEL3-{r}-{k}.slp')).write_text(fmt(t))
        out.update(linear=r,gate_counts=ops)
    out['seconds']=time.monotonic()-t0
    (HERE/'DPS48-JOINT-NOVEL3-EXHAUSTIVE.json').write_text(json.dumps(out,indent=2)+'\n');print(out,flush=True)
if __name__=='__main__':run()
