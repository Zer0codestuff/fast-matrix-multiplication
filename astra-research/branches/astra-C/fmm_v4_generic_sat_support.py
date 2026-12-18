"""A support/projective-line SAT relaxation. Unsat is exact; sat is not a tensor."""
import argparse,json,gzip
from itertools import product,combinations,permutations
import sympy as sp
from fmm_walsh_witness import D as STRASSEN
from pathlib import Path
import z3 as Z
P=list((p,q,p^q) for p,q in product(range(4),repeat=2))
V=(2,1,3)
g=lambda u: tuple((u[f]*V[f])^(u[(f+1)%3]*V[(f+1)%3]) for f in range(3))
cube={g(u):u for u in product(range(2),repeat=3)}
R={p:(7,4,2,1)[sum(u)] for p,u in cube.items()}
DIM=tuple(tuple(sum((a^b)==p for a in (0,0,V[f]) for b in (0,0,V[(f+1)%3])) for p in range(4)) for f in range(3))
def parity(x):return x.bit_count()%2
def model(u,v,w,timeout,dump=None,resource=False,labels=False,anchor=False,setup=None,action=None):
    if setup is not None:
        global P,DIM,R
        P,DIM,ROWS=setup
        R={tuple(x["pattern"]):x["required"] for x in ROWS if x["required"]}
        mode={tuple(x["pattern"]):x["mode"] for x in ROWS}
        rigidity={tuple(x["pattern"]) for x in ROWS if x["mm2"]}
    else:
        mode={p:tuple(DIM[f][q] for f,q in enumerate(p)) for p in P}
        rigidity={(0,0,0)}
    n=u+v+w; kinds=[4]*u+[2]*v+[1]*w
    opt=Z.Tactic("sat").solver();opt.set(timeout=timeout)
    X={(s,f,p):Z.Bool(f"x_{s}_{f}_{p}") for s in range(n) for f in range(3) for p in range(4)}
    D={(s,t,f,p):Z.Bool(f"=_{s}_{t}_{f}_{p}") for s,t in combinations(range(n),2) for f in range(3) for p in range(4)}
    def eq(s,t,f,p):return D[min(s,t),max(s,t),f,p]
    def PB(xs,n):return Z.PbGe([(x,1) for x in xs],n)
    def EQ(xs,n):return Z.PbEq([(x,1) for x in xs],n)
    ords=[]
    typ2={}
    for s,k in enumerate(kinds):
        for f in range(3):
            opt.add(Z.Or(*(X[s,f,p] for p in range(4))))
            for p in range(4):
                if DIM[f][p]==0:opt.add(Z.Not(X[s,f,p]))
        tag=[]
        if k==1:
            for f in range(3):opt.add(EQ([X[s,f,p] for p in range(4)],1))
            for ps in product(range(4),repeat=3):
                if ps[0]^ps[1]^ps[2]: opt.add(Z.Not(Z.And(*(X[s,f,p] for f,p in enumerate(ps)))))
        if k==2:
            tag=[Z.Bool(f't_{s}_{j}') for j in range(12)]
            opt.add(EQ(tag,1))
            spec=[]
            for ell in (1,2,3):
                for a,b in product(range(2),repeat=2):spec.append((ell,(a,b,a^b)))
            for t,(ell,code) in enumerate(spec):
                for f in range(3):
                    for p in range(4):
                        if parity(ell&p)!=code[f]:opt.add(Z.Implies(tag[t],Z.Not(X[s,f,p])))
            typ2[s]=tag
        # Seeds of the same size can be permuted.
        ords.append(list(reversed([X[s,f,p] for f in range(3) for p in range(4)]+tag)))
        if s and kinds[s-1]==k:
            small,big=ords[s-1],ords[s]
            opt.add(Z.Or(Z.And(*(a==b for a,b in zip(small,big))),
                         *(Z.And(Z.Not(small[j]),big[j],*(a==b for a,b in zip(small[:j],big[:j])))
                           for j in range(len(small)))))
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
                opt.add(PB(l,mode[ps][f]))
            uniq=[]
            for s in range(n):
                uniq.append(Z.And(x[s],*(Z.Not(Z.And(x[t],*(eq(t,s,f,p) for f,p in enumerate(ps)))) for t in range(s))))
            opt.add(PB(uniq,r))
            for omit in range(3):
                fs=[f for f in range(3) if f!=omit]
                reps=[]
                for s in range(n):
                    reps.append(Z.And(x[s],*(Z.Not(Z.And(x[t],*(eq(t,s,f,ps[f]) for f in fs))) for t in range(s))))
                opt.add(PB(reps,r))
            if ps in rigidity:
                for s,t in combinations(range(n),2):
                    for f in range(3):opt.add(Z.Implies(Z.And(EQ(x,7),x[s],x[t]),Z.Not(eq(s,t,f,0))))
        else:
            opt.add(Z.Not(EQ(x,1)))
            ae=[Z.And(*(Z.Implies(Z.And(x[s],x[t]),eq(s,t,f,p)) for s,t in combinations(range(n),2))) for f,p in enumerate(ps)]
            opt.add(Z.Implies(EQ(x,2),Z.And(*ae)))
            opt.add(Z.Implies(EQ(x,3),PB(ae,2)))
            pairs=Z.And(*(Z.Implies(x[s],Z.Or(*(Z.And(x[t],*(eq(s,t,f,p) for f,p in enumerate(ps))) for t in range(n) if t!=s))) for s in range(n)))
            opt.add(Z.Implies(EQ(x,4),Z.Or(*ae,pairs)))
    if action is not None:
        grade_index={}; basis=[]
        for f in range(3):
            bs=[[] for _ in range(4)]
            for i,j in product(range(3),repeat=2):
                g=action[f][i]^action[(f+1)%3][j]
                grade_index[f,i,j]=(g,len(bs[g]))
                bs[g].append((i,j))
            basis.append(bs)
        TRUE={p:set() for p in P}
        for i,j,k in product(range(3),repeat=3):
            entries=(grade_index[0,i,k],grade_index[1,k,j],grade_index[2,j,i])
            TRUE[tuple(p for p,q in entries)].add(tuple(q for p,q in entries))
        Y={(s,f,p,i):Z.Bool(f"sup_{s}_{f}_{p}_{i}") for s in range(n) for f in range(3)
           for p in range(4) for i in range(DIM[f][p])}
        for s in range(n):
            for f,p in product(range(3),range(4)):
                opt.add(X[s,f,p]==Z.Or(*(Y[s,f,p,i] for i in range(DIM[f][p]))))
        for s,t in combinations(range(n),2):
            for f,p in product(range(3),range(4)):
                opt.add(Z.Implies(Z.And(X[s,f,p],X[t,f,p],eq(s,t,f,p)),
                        Z.And(*(Y[s,f,p,i]==Y[t,f,p,i] for i in range(DIM[f][p])))))
        for ps in P:
            # One mandatory monomial coefficient per true triple, no singleton
            # unwanted coefficient, in the chosen coordinate bases.
            T=TRUE[ps]; m=tuple(DIM[f][p] for f,p in enumerate(ps))
            for J in product(*(range(d) for d in m)):
                cov=[Z.And(*(Y[s,f,p,j] for f,(p,j) in enumerate(zip(ps,J)))) for s in range(n)]
                if J in T:opt.add(Z.Or(*cov))
                else:opt.add(Z.Not(EQ(cov,1)))
            if T and all(len({j[f] for j in T})==len(T) for f in range(3)):
                c=contrib[ps]
                for s in range(n):
                    Dg=[Z.And(*(Y[s,f,p,i] == (i==j) for f,(p,j) in enumerate(zip(ps,J))
                                 for i in range(DIM[f][p]))) for J in T]
                    opt.add(Z.Implies(Z.And(EQ(c,len(T)),c[s]),Z.Or(*Dg)))
    z0=contrib[(0,0,0)]
    is_exact7=EQ(z0,7)
    if resource:
        free0=z0[:u]
        line=[2,1,3]
        jc=[[Z.And(z0[s],Z.Or(*typ2[s][4*line.index(a):4*(line.index(a)+1)]))
              for s in range(u,u+v)] for a in range(1,4)]
        rows=json.loads(Path('C-FMM-57-v4-resource-general-result.json').read_text())
        good=[]
        for r in rows:
            if r['u']!=u or r['mincost']>r['L']:continue
            u0,s0,j=r['u0'],r['s0'],r['j']
            k0=s0-u0;l=sum(j)
            if l>v or k0-l>w or k0==v+w:continue
            if s0==7 and u0==u:continue
            good.append(Z.And(EQ(free0,u0),EQ(z0,s0),*(EQ(x,y) for x,y in zip(jc,j))))
        opt.add(Z.Or(*good))
    if labels:
        L=[[Z.Bool(f'strassen_label_{s}_{j}') for j in range(7)] for s in range(n)]
        Q=[Z.Bool(f'strassen_perm_{j}') for j in range(6)]
        opt.add(EQ(Q,1))
        for s in range(n):
            opt.add(Z.Implies(z0[s],EQ(L[s],1)),Z.Implies(Z.Not(z0[s]),EQ(L[s],0)))
        for s,t in combinations(range(n),2):
            for j in range(7):opt.add(Z.Implies(is_exact7,Z.Not(Z.And(L[s][j],L[t][j]))))
        sub_ranks={}
        for mask in range(1,1<<7):
            J=[j for j in range(7) if mask>>j&1]
            ranks=tuple(sp.Matrix([STRASSEN[i][f] for i in J]).rank() for f in range(3))
            col=tuple(any(len(J)==1 or sp.Matrix([STRASSEN[i][f] for i in J if i!=k]).rank()<ranks[f] for k in J) for f in range(3))
            sub_ranks[mask]=(len(J),ranks,col)
        PM=list(permutations(range(3)))
        for ps in P:
            if ps in R or ps.count(0)!=1:continue
            x=contrib[ps]; f0=ps.index(0)
            vec=next(f for f in range(3) if f!=f0 and DIM[f][ps[f]]==2)
            specs=[Z.Or(*(Z.And(x[s],L[s][j]) for s in range(n))) for j in range(7)]
            hu=[Z.And(x[s],Z.Not(z0[s])) for s in range(n)]
            same=Z.And(*(Z.Implies(Z.And(x[s],x[t],z0[s],z0[t]),eq(s,t,vec,ps[vec]))
                           for s,t in combinations(range(n),2)))
            for mask,(count,rs,col) in sub_ranks.items():
                hit=Z.And(is_exact7,*(x if mask>>j&1 else Z.Not(x) for j,x in enumerate(specs)))
                for t in range(6):
                    d=rs[PM[t][f0]]; cp=col[PM[t][f0]]
                    if cp:opt.add(Z.Implies(Z.And(hit,Q[t]),PB(hu,1)))
                    if d+2>count:opt.add(Z.Implies(Z.And(hit,Q[t],Z.Not(PB(hu,d+2-count))),same))
    if anchor:
        import numpy as np
        from fmm_v4_laderman_search import eig_seeds
        RR,_,_=eig_seeds()
        assert (u,v,w)==(4,3,1) and not resource
        GG=((0,0,2),(0,0,1),(0,0,3))
        sol=[]
        for y,st,F,M in RR:
            LL=[[F[f,[i for i in range(9) if (GG[f][i//3]^GG[(f+1)%3][i%3])==p]] for p in range(4)] for f in range(3)]
            support=[tuple(v.any() for v in group) for group in LL]
            K=len(y)
            tag=0
            if K==2:
                C=[(e,a,b) for e in (1,2,3) for a,b in product(range(2),repeat=2)]
                tag=next(j for j,(e,a,b) in enumerate(C)
                         if all(not on or parity(p&e)==(a,b,a^b)[f] for f,grp in enumerate(support) for p,on in enumerate(grp)))
            order=4096*tag+sum(1<<(4*f+p) for f,grp in enumerate(support) for p,on in enumerate(grp) if on)
            sol.append(((-K,order),tag,support,LL))
        sol.sort(key=lambda t:t[0])
        for s,(_,tag,support,LS) in enumerate(sol):
            for f,grp in enumerate(support):
                for p,on in enumerate(grp):opt.add(X[s,f,p]==bool(on))
            if s in typ2:opt.add(typ2[s][tag])
        for s,t in combinations(range(n),2):
            for f,p in product(range(3),range(4)):
                if sol[s][2][f][p] and sol[t][2][f][p]:
                    a,b=sol[s][3][f][p],sol[t][3][f][p]
                    # Components are exact dyadic rationals.
                    assert np.max(np.abs(a))<=8 and np.max(np.abs(b))<=8
                    proportional=not (np.outer(a,b)-np.outer(b,a)).any()
                    opt.add(eq(s,t,f,p)==bool(proportional))
    if dump:
        Path(f"{dump}-{u}-{v}-{w}.smt2.gz").write_bytes(gzip.compress(opt.to_smt2().encode()))
    r=opt.check()
    out=dict(u=u,v=v,w=w,status=str(r),timeout_ms=timeout)
    if r==Z.sat:
        m=opt.model(); get=lambda x:Z.is_true(m.eval(x,model_completion=True))
        out['grade_supports']=[[[p for p in range(4) if get(X[s,f,p])] for f in range(3)] for s in range(n)]
        out['modes']={s:next(j for j,x in enumerate(t) if get(x)) for s,t in typ2.items()}
        out['active_counts']=[(p,sum(get(x) for x in contrib[p])) for p in P]
        if action is not None:
            out['coordinate_supports']=[[[[i for i in range(DIM[f][p]) if get(Y[s,f,p,i])]
                                         for p in range(4)] for f in range(3)] for s in range(n)]
    if r==Z.unknown:out['reason']=opt.reason_unknown()
    return out
if __name__=="__main__":
    a=argparse.ArgumentParser()
    a.add_argument('--out',required=True);a.add_argument('--ms',type=int,default=6000)
    a.add_argument('--u',type=int);a.add_argument('--v',type=int)
    a.add_argument('--budget',type=int,default=22)
    a.add_argument('--dump-prefix')
    a.add_argument('--resource',action='store_true')
    a.add_argument('--labels',action='store_true')
    a.add_argument('--anchor-laderman',action='store_true')
    cfg=a.parse_args();u, v=cfg.u,cfg.v
    res=[]
    for a0 in range(1,6) if u is None else [u]:
        for b0 in range((cfg.budget-4*a0)//2+1) if v is None else [v]:
            c0=cfg.budget-4*a0-2*b0
            if c0<0:continue
            val=model(a0,b0,c0,cfg.ms,cfg.dump_prefix,cfg.resource,cfg.labels,cfg.anchor_laderman)
            res.append(val);print({k:v for k,v in val.items() if k not in ('grade_supports','modes','active_counts')},flush=True)
            Path(cfg.out).write_text(json.dumps(res,indent=2))
