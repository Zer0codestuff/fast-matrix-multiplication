#!/usr/bin/env python3
"""Rank15 global branch: both exact light-slice orbits plus cuts from F14/F19."""
from residual_sat import *
from prepare_fano_coverage import get,D
from collections import defaultdict
def main(name,light,budget):
    R=json.loads((D/(name+'_residual_8cube.json')).read_text());Q=[x%2 for x in R['residual']]
    T,revert,M,Mi=light_change(Q,light);C,X=encode(T,[],15,lex=True,light=True,even=True)
    F=json.loads((D/(name+'_residual_nilpotent_pencil_windows.json')).read_text())
    all_H=[];all_planes=[]
    for m in range(3):
        def mix_mode(y):
            q=[0,0,0];q[m]=y;return revert([tuple(q)])[0][m]
        U=[mix_mode(1<<j) for j in range(8)]
        L=system(U);assert len(L)==8
        def dual(y):return sum(((y&u).bit_count()%2)<<j for j,u in enumerate(U))
        def fval(t,u,mode=None):
            if mode is None:mode=m
            out=False
            for j in bits(u):out=C.XOR(out,X[t][mode][j])
            return out
        def match(Y,a):
            A=True
            for j,y in enumerate(Y):A=C.AND(A,y if a>>j&1 else C.NEG(y))
            return A
        # The four-element special plane index set is intrinsic and verified.
        A0=list(map(int,F[m]));assert len(A0)==3 and A0[0]^A0[1]==A0[2]
        Hall=[]
        for a in A0:
            ah=dual(a);H=[fval(i,ah) for i in range(15)];Hall.append(H)
            C.add(C.tally(H,6))
            S=F[m][str(a)]['masks_s_mod_c']
            EE=[solve(L,q) for q in range(1,256) if not (a&q).bit_count()%2 and sum((s&q).bit_count()%2 for s in S)==16]
            assert len(EE)==2
            E=[C.OR(*(match(Z[m],q) for q in EE)) for Z in X]
            C.add(C.tally(H+H+E,15))
        all_H.append(Hall);all_planes.append([dual(a) for a in A0[:2]])
        out=[C.OR(x,y) for x,y in zip(Hall[0],Hall[1])]
        C.add(C.tally(out,11))
        for _,P in get(name,m)['full_rank_fano_planes']:
            x,y,z=map(dual,P)
            H=[C.NEG(C.OR(C.OR(fval(i,x),fval(i,y)),fval(i,z))) for i in range(15)]
            C.add(C.NEG(C.tally(H,2)))
    if '--pair-cuts' in sys.argv:
        # Rank4 slice and pairwise vanishing: on its six active terms,
        # the two other projected signature spans each have dimension exactly one.
        for m in range(3):
            for H in all_H[m]:
                more=C.tally(H,7)
                for k in range(3):
                    if k==m:continue
                    a,b=all_planes[k]
                    support=[[] for i in range(4)]
                    for t in range(15):
                        r,s=fval(t,a,k),fval(t,b,k)
                        for x in range(1,4):
                            support[x].append(C.AND(H[t],C.AND(r if x&1 else C.NEG(r),s if x&2 else C.NEG(s))))
                    P=[C.tally(w,1) for w in support[1:]]
                    for x,y in itertools.combinations(P,2):C.add(more,C.NEG(x),C.NEG(y))
    S=Cadical195(bootstrap_with=C.clauses,with_proof=True);S.conf_budget(budget)
    t=time.monotonic();R=S.solve_limited();s=S.accum_stats()
    print('light',light,'nilpotent rank15 sat',R,'elapsed',round(time.monotonic()-t,3),'stats',s,'variables',C.n,'clauses',len(C.clauses),flush=True)
    path=D/(name+'_rank15_nilpotent_light'+str(light))
    if R is False:
        A=S.get_proof();cnf='p cnf %s %s\n'%(C.n,len(C.clauses))+'\n'.join(' '.join(map(str,L))+' 0' for L in C.clauses)+'\n'
        proof='\n'.join(A)+'\n'
        with gzip.open(str(path)+'.cnf.gz','wt') as f:f.write(cnf)
        with gzip.open(str(path)+'.drat.gz','wt') as f:f.write(proof)
    if R is True:
        SS=set(i for i in S.get_model() if i>0);SV={i:i in SS for i in range(1,C.n+1)}
        U=revert([tuple(sum(C.val(v,SV)<<i for i,v in enumerate(y)) for y in row) for row in X])
        assert [sum((a>>i&1)*(b>>j&1)*(c>>k&1) for a,b,c in U)%2 for i,j,k in itertools.product(range(8),repeat=3)]==Q
        print('VERIFIED rank15 factors',U,flush=True)
        Path(str(path)+'.json').write_text(json.dumps({'rank':15,'masks':U},separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201',int(sys.argv[2]) if len(sys.argv)>2 else 4,int(sys.argv[3]) if len(sys.argv)>3 else 750000)
