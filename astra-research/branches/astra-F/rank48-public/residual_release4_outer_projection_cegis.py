#!/usr/bin/env python3
"""Outer-pencil SAT with lazy exact substitution cuts; SAT is not a full-tensor solution."""
import argparse
from itertools import product,combinations
import time,json,gzip
from residual_sat import CNF,Cadical195
from residual_release4_six_outer_substitution import prepare,D,ab,add,compatible,check

def main(args):
    n=args.name;x,y,z=args.counts;N=x+y+z
    assert x+y>=4 and x+z>=2 and y+z>=2 and 4<=N<=20
    _,I,_,_,_,G=prepare(n);A=sum(G,[])
    Q=[add(ab(*g[0][:2]),ab(*g[1][:2])) for g in G]
    L=[1]*x+[2]*y+[3]*z
    C=CNF();X=[[[C.new() for k in range(11)] for m in range(2)] for i in range(N)]
    def fold(func,vs,start=False):
        for v in vs:start=func(start,v)
        return start
    def Or(vs):return fold(C.OR,vs)
    for t in X:
        for f in t:C.add(*f)
    for i in range(N-1):
        if L[i]!=L[i+1]:continue
        eq=True
        for a,b in reversed(list(zip(X[i][1]+X[i][0],X[i+1][1]+X[i+1][0]))):
            C.add(C.NEG(eq),C.NEG(a),b);eq=C.AND(eq,C.NEG(C.XOR(a,b)))
        C.add(C.NEG(eq))
    for g,i,j in product(range(2),range(11),range(11)):
        C.assert_parity([C.AND(t[0][i],t[1][j]) for k,t in zip(L,X) if k>>g&1],bool(Q[g][j]>>i&1))
    P=[];U0=set()
    for J in product(range(3),repeat=4):
        W=[[t[m] for m,t in zip(J,A) if m==i] for i in range(3)]
        f=[compatible(w) for w in W]
        if all(v is not None for v in f):
            P.append((J,W));U0.add(tuple(tuple(u) for u in f[:2]))
    P.sort(key=lambda t:(sum(x==2 for x in t[0]),sum(abs(len(t[1][i])-2) for i in (0,1))))
    UB={J:W for J,W in P}
    def concrete(F):
        zero={}
        for i,k in product(range(N),range(2)):
            G=X[i][k];W=F[k]
            zero[i,k]=C.NEG(Or(fold(C.XOR,(G[8+j] for j,u in enumerate(W) if u>>b&1),G[b]) for b in range(8)))
        C.add(C.NEG(C.tally([C.OR(zero[i,0],zero[i,1]) for i in range(N)],4)))
    for F in sorted(U0):concrete(F)
    def span(words):
        W={0}
        for a in words:W|={x^a for x in W}
        return tuple(sorted(W))
    CC={};DC=set();RC={};WC={}
    def wbad(k,I,const):
        key=k,I,const
        if key in RC:return RC[key]
        iv=k,I
        if iv not in WC:WC[iv]=[fold(C.XOR,(X[i][k][j] for i in I)) for j in range(11)]
        W=WC[iv]
        p=C.NEG(Or(W[j] if not (const>>j&1) else C.NEG(W[j]) for j in range(8,11)))
        q=Or(W[j] if not (const>>j&1) else C.NEG(W[j]) for j in range(8))
        r=C.AND(p,q);RC[key]=r;return r
    def incompat(id0,k,O):
        if not id0:return False
        key=(id0,k,O)
        if key in CC:return CC[key]
        tests=[wbad(k,I,const) for r in range(1,len(id0)+1) for I in combinations(id0,r) for const in O]
        v=Or(tests);CC[key]=v;return v
    def symbolic(IA,IB,J):
        k=(IA,IB,J)
        if k in DC:return False
        O=UB[J];DC.add(k)
        C.add(incompat(IA,0,span(O[0])),incompat(IB,1,span(O[1])))
        return True
    groups=[tuple(i for i,k in enumerate(L) if k==s) for s in (1,2,3)]
    def expanded(a,b,J):
        count=[[sum(mask>>i&1 for i in D0) for D0 in groups] for mask in (a,b)]
        picks=[]
        for i,T in enumerate(groups):
            picks.append([(u,v) for u in combinations(T,count[0][i]) for v in combinations([j for j in T if j not in u],count[1][i])])
        tot=0
        for W in product(*picks):
            IA=tuple(j for a,b in W for j in a);IB=tuple(j for a,b in W for j in b)
            if symbolic(IA,IB,J):tot+=1
        return tot
    if args.static:
        policies={}
        for J,O in P:policies[(span(O[0]),span(O[1]))]=J
        for J in policies.values():
            for slots in combinations(range(N),4):
                for v in range(16):
                    IA=tuple(j for k,j in enumerate(slots) if v>>k&1);IB=tuple(j for k,j in enumerate(slots) if not(v>>k&1))
                    symbolic(IA,IB,J)
    S=Cadical195(bootstrap_with=C.clauses,with_proof=True);np=len(C.clauses);start=time.monotonic();nc=0;out=[];res=None
    def get():
        V={i for i in S.get_model() if i>0}
        T=[tuple(sum((u in V)<<j for j,u in enumerate(f)) for f in t) for t in X]
        assert all(a and b for a,b in T)
        for g in range(2):
            W=[0]*11
            for i,(a,b) in enumerate(T):
                if L[i]>>g&1:
                    for j,v in enumerate(ab(a,b)):W[j]^=v
            assert tuple(W)==Q[g]
        return T
    print('counts',args.counts,'native vars',C.n,'clauses',len(C.clauses),'base projections',len(U0),flush=True)
    for t in range(args.iters):
        if time.monotonic()-start>args.seconds:break
        S.conf_budget(args.conflicts);res=S.solve_limited();nc=t+1
        if res is None:
            if (t+1)%10==0:print('no model within incremental budget',t+1,'cuts',len(DC),'cpu',round(time.monotonic()-start,1),flush=True)
            continue
        if res is False:print('UNSAT exact outer necessary model',t+1,flush=True);break
        T=get();V=check(A,T,P)
        if not V:
            print('admissible outer model survives projection test: inner unknown',t+1,T,flush=True);break
        a,b,J,W=V
        assert expanded(a,b,J)>0
        S.append_formula(C.clauses[np:]);np=len(C.clauses)
        out.append((a,b,J,W))
        if (t+1)%10==0:print('model iteration',t+1,len(DC),'vars',C.n,'clauses',np,'cpu',round(time.monotonic()-start,1),flush=True)
    data={'released':I,'support':args.counts,'iters':nc,'projection_symbolic_cuts':len(DC),'res':res,'stats':S.accum_stats(),'clauses':np,'vars':C.n,'cuts':out}
    if res is True and not V:data['outer_model']=T
    elif res is True:data['res']='last model cut, bound exhausted'
    ident=''.join(map(str,args.counts))+('_static' if args.static else '')
    (D/(n+'_release4_outer_projection_'+ident+'.json')).write_text(json.dumps(data,separators=(',',':'))+'\n')
    if res is False:
        with gzip.open(D/'proofs'/('release4_outer_projection_'+ident+'.cnf.gz'),'wt',compresslevel=3) as f:
            f.write(f'p cnf {C.n} {np}\n')
            for row in C.clauses:f.write(' '.join(map(str,row+[0]))+'\n')
        # CaDiCaL195's native binary proof file uses a binary handle, rewind and stream.
        from shutil import copyfileobj
        import pysolvers
        pysolvers.flushpr(S.prfp)
        src=S.prfile
        src.seek(0)
        with gzip.open(D/'proofs'/('release4_outer_projection_'+ident+'.bdrat.gz'),'wb',compresslevel=3) as f:
            copyfileobj(src,f)
    print('status',data['res'],'iters',nc,'cuts',len(DC),'stats',data['stats'],flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('counts',nargs=3,type=int);p.add_argument('--name',default='4x4x4_48_201');p.add_argument('--static',action='store_true');p.add_argument('--iters',type=int,default=300);p.add_argument('--seconds',type=int,default=180);p.add_argument('--conflicts',type=int,default=400000);main(p.parse_args())
