#!/usr/bin/env python3
"""Necessary C-code feasibility for rank16 with D∩W one-dimensional."""
from residual_sat import CNF,Cadical195
from prepare_fano_coverage import get,D
from find_rank3_completion import system,solve
from residual_structure import mat_trans
from collections import Counter
import itertools,time,json,sys
def main(name,light,l,budget):
    R=get(name,2);rk=R['rank_each_nonzero_slice'];P=R['full_rank_fano_planes']
    j=(light&-light).bit_length()-1;rows=[light]+[1<<i for i in range(8) if i!=j]
    A=system(rows);assert len(A)==8
    back=mat_trans(rows);Xback=system(back)
    R0={}
    for row in (D/'residual_light_idempotent_distance_201.log').read_text().splitlines():
        p,i,r,s=map(int,row.split())
        if p==light:R0[i]=r
    assert len(R0)==127
    C=CNF()
    X=[[int(n<8)==1]+[C.new() for i in range(7)] for n in range(16)]
    def val(v,u):
        t=False
        for i in range(8):
            if u>>i&1:t=C.XOR(t,v[i])
        return t
    # Active labels independent not assumed in C. Inactive first seven labels are
    # independent and number eight has one chosen dependence of weight l.
    Y=[[C.new() for i in range(7)] for j in range(7)]
    for i,j in itertools.product(range(7),repeat=2):
        C.assert_parity([C.AND(X[8+i][k+1],Y[k][j]) for k in range(7)],i==j)
    for k in range(1,8):
        C.assert_parity([X[15][k]]+[X[8+i][k] for i in range(l-1)],False)
    F={q:[val(x,solve(A,q)) for x in X] for q in range(1,256)}
    for q,R in F.items():C.add(C.tally(R,rk[q-1]))
    for q,d in R0.items():C.add(C.tally(F[q][8:],d))
    for _,v in P:
        p,q,r=v
        H=[C.NEG(C.OR(C.OR(u,v),w)) for u,v,w in zip(F[p],F[q],F[r])]
        C.add(C.NEG(C.tally(H,3)))
    S=json.loads((D/(name+'_residual_nilpotent_pencil_windows.json')).read_text())[2]
    special=list(map(int,S));r=16 if l>1 else 15
    def match(a,u):
        ok=True
        for j,y in enumerate(a):ok=C.AND(ok,y if u>>j&1 else C.NEG(y))
        return ok
    for m in special:
        W=S[str(m)]['masks_s_mod_c']
        P0=[sum(((a&x).bit_count()%2)<<j for j,x in enumerate(rows)) for a in range(1,256) if not (a&m).bit_count()%2 and sum((a&u).bit_count()%2 for u in W)==16]
        assert len(P0)==2
        E=[C.OR(*(match(Z,p) for p in P0)) for Z in X]
        U=F[m];C.add(C.tally(U+U+E,60-3*r))
    C.add(C.tally([C.OR(x,y) for x,y in zip(F[special[0]],F[special[1]])],11 if l==1 else 7))
    if l==1:
        for j in range(8):C.assert_parity([x[j] for x in X],False)
    for i in range(15):
        if i in (7,7+l-1,14):continue
        eq=True
        for a,b in reversed(list(zip(X[i][1:],X[i+1][1:]))):
            C.add(C.NEG(eq),C.NEG(a),b);eq=C.AND(eq,C.NEG(C.XOR(a,b)))
    s=Cadical195(bootstrap_with=C.clauses);s.conf_budget(budget)
    t=time.monotonic();z=s.solve_limited();stats=s.accum_stats()
    print('light',light,'unique inactive relation weight',l,'sat',z,'conflicts',stats['conflicts'],'sec',round(time.monotonic()-t,3),'vars',C.n,flush=True)
    if z is True:
        S={i for i in s.get_model() if i>0};M={i:i in S for i in range(1,C.n+1)}
        U=[solve(Xback,sum(C.val(t,M)<<j for j,t in enumerate(x))) for x in X]
        assert all(sum((u&q).bit_count()%2 for u in U)>=rk[q-1] for q in range(1,256))
        assert all(sum((u&q).bit_count()%2 for u in U[8:])>=d for q,d in R0.items())
        print('verified necessary C cover',U,flush=True)
        (D/(name+'_C_cover_light'+str(light)+'_relation'+str(l)+'.json')).write_text(json.dumps({'masks':U,'status':'necessary only'},separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
