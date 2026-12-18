"""A support/projective-line SAT relaxation. Unsat is exact; sat is not a tensor."""
import argparse,json,gzip
from itertools import product,combinations
from pathlib import Path
import z3 as Z
P=list((p,q,p^q) for p,q in product(range(4),repeat=2))
V=(1,2,3)
g=lambda u: tuple((u[f]*V[f])^(u[(f+1)%3]*V[(f+1)%3]) for f in range(3))
cube={g(u):u for u in product(range(2),repeat=3)}
R={p:(7,4,2,1)[sum(u)] for p,u in cube.items()}
DIM=tuple(tuple(sum((a^b)==p for a in (0,0,V[f]) for b in (0,0,V[(f+1)%3])) for p in range(4)) for f in range(3))
def parity(x):return x.bit_count()%2
def model(u,v,w,timeout,dump=None):
    n=u+v+w; kinds=[4]*u+[2]*v+[1]*w
    opt=Z.Solver();opt.set(timeout=timeout)
    X={(s,f,p):Z.Bool(f"x_{s}_{f}_{p}") for s in range(n) for f in range(3) for p in range(4)}
    D={(s,t,f,p):Z.Bool(f"=_{s}_{t}_{f}_{p}") for s,t in combinations(range(n),2) for f in range(3) for p in range(4)}
    def eq(s,t,f,p):return D[min(s,t),max(s,t),f,p]
    def PB(xs,n):return Z.PbGe([(x,1) for x in xs],n)
    def EQ(xs,n):return Z.PbEq([(x,1) for x in xs],n)
    ords=[]
    typ2={}
    for s,k in enumerate(kinds):
        for f in range(3):opt.add(Z.Or(*(X[s,f,p] for p in range(4))))
        tag=Z.IntVal(0)
        if k==1:
            for f in range(3):opt.add(EQ([X[s,f,p] for p in range(4)],1))
            for ps in product(range(4),repeat=3):
                if ps[0]^ps[1]^ps[2]: opt.add(Z.Not(Z.And(*(X[s,f,p] for f,p in enumerate(ps)))))
        if k==2:
            tag=Z.Int(f't_{s}')
            opt.add(tag>=0,tag<12)
            spec=[]
            for ell in (1,2,3):
                for a,b in product(range(2),repeat=2):spec.append((ell,(a,b,a^b)))
            for t,(ell,code) in enumerate(spec):
                for f in range(3):
                    for p in range(4):
                        if parity(ell&p)!=code[f]:opt.add(Z.Implies(tag==t,Z.Not(X[s,f,p])))
            typ2[s]=tag
        # Seeds of the same size can be permuted.
        ords.append(4096*tag+Z.Sum(*(Z.If(X[s,f,p],1<<(f*4+p),0) for f in range(3) for p in range(4))))
        if s and kinds[s-1]==k:opt.add(ords[s-1]<=ords[s])
    for f in range(3):
        for p in range(4):
            if DIM[f][p]==1:
                for s,t in combinations(range(n),2):opt.add(eq(s,t,f,p))
            for a,b,c in combinations(range(n),3):
                x,y,z=eq(a,b,f,p),eq(a,c,f,p),eq(b,c,f,p)
                opt.add(Z.Implies(Z.And(x,y),z),Z.Implies(Z.And(x,z),y),Z.Implies(Z.And(y,z),x))
    contrib={}
    for ps in P:
        x=[Z.Bool(f"c_{ps}_{s}") for s in range(n)]
        for s in range(n):opt.add(x[s]==Z.And(*(X[s,f,p] for f,p in enumerate(ps))))
        contrib[ps]=x
        if ps in R:
            r=R[ps]
            opt.add(PB(x,r))
            for f,p in enumerate(ps):
                l=[]
                for s in range(n):
                    l.append(Z.And(x[s],*(Z.Not(Z.And(x[t],eq(t,s,f,p))) for t in range(s))))
                opt.add(PB(l,DIM[f][p]))
            uniq=[]
            for s in range(n):
                uniq.append(Z.And(x[s],*(Z.Not(Z.And(x[t],*(eq(t,s,f,p) for f,p in enumerate(ps)))) for t in range(s))))
            opt.add(PB(uniq,r))
            if ps==(0,0,0):
                for s,t in combinations(range(n),2):
                    for f in range(3):opt.add(Z.Implies(Z.And(EQ(x,7),x[s],x[t]),Z.Not(eq(s,t,f,0))))
        else:
            opt.add(Z.Not(EQ(x,1)))
            ae=[Z.And(*(Z.Implies(Z.And(x[s],x[t]),eq(s,t,f,p)) for s,t in combinations(range(n),2))) for f,p in enumerate(ps)]
            opt.add(Z.Implies(EQ(x,2),Z.And(*ae)))
            opt.add(Z.Implies(EQ(x,3),PB(ae,2)))
            pairs=Z.And(*(Z.Implies(x[s],Z.Or(*(Z.And(x[t],*(eq(s,t,f,p) for f,p in enumerate(ps))) for t in range(n) if t!=s))) for s in range(n)))
            opt.add(Z.Implies(EQ(x,4),Z.Or(*ae,pairs)))
    if dump:
        Path(f"{dump}-{u}-{v}-{w}.smt2.gz").write_bytes(gzip.compress(opt.to_smt2().encode()))
    r=opt.check()
    out=dict(u=u,v=v,w=w,status=str(r),timeout_ms=timeout)
    if r==Z.sat:
        m=opt.model(); get=lambda x:Z.is_true(m.eval(x,model_completion=True))
        out['grade_supports']=[[[p for p in range(4) if get(X[s,f,p])] for f in range(3)] for s in range(n)]
        out['modes']={s:m.eval(t).as_long() for s,t in typ2.items()}
        out['active_counts']=[(p,sum(get(x) for x in contrib[p])) for p in P]
    if r==Z.unknown:out['reason']=opt.reason_unknown()
    return out
if __name__=="__main__":
    a=argparse.ArgumentParser()
    a.add_argument('--out',required=True);a.add_argument('--ms',type=int,default=6000)
    a.add_argument('--u',type=int);a.add_argument('--v',type=int)
    a.add_argument('--budget',type=int,default=22)
    a.add_argument('--dump-prefix')
    cfg=a.parse_args();u, v=cfg.u,cfg.v
    res=[]
    for a0 in range(1,6) if u is None else [u]:
        for b0 in range((cfg.budget-4*a0)//2+1) if v is None else [v]:
            c0=cfg.budget-4*a0-2*b0
            if c0<0:continue
            val=model(a0,b0,c0,cfg.ms,cfg.dump_prefix)
            res.append(val);print({k:v for k,v in val.items() if k not in ('grade_supports','modes','active_counts')},flush=True)
            Path(cfg.out).write_text(json.dumps(res,indent=2))
