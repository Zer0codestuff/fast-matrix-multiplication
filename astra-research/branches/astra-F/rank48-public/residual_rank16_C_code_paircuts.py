#!/usr/bin/env python3
"""C-only necessary constraints, tight pair overlaps, and exact lazy zero-domain cuts."""
from residual_rank16_fixed_C_subspace import *
from prepare_fano_coverage import get,D
from collections import Counter
import itertools,time,json,random
def main(name,light,budget,maxround):
    r=16;R=json.loads((D/(name+'_residual_8cube.json')).read_text());Q=[x%2 for x in R['residual']]
    S=slices(Q,2);M={x:choose_comb(S,x) for x in range(1,256)}
    V={x:mat_trans(v) for x,v in M.items()};rk={x:rank(v) for x,v in M.items()}
    J=[light]+[1<<i for i in range(8) if i!=next(bits(light))]
    W=system(J);Winv=system(mat_trans(J))
    C=CNF();X=[[i<8]+[C.new() for j in range(7)] for i in range(r)]
    F={};T={};TI={}
    def f(t,u):
        y=False
        for j in bits(u):y=C.XOR(y,X[t][j])
        return y
    for q in range(1,256):
        a=solve(W,q);F[q]=[f(j,a) for j in range(r)]
    def tt(q,k):
        h=(q,k)
        if h not in T:T[h]=C.tally(F[q],k)
        return T[h]
    def ii(q,k):
        h=(min(q,q^light),k)
        if h not in TI:TI[h]=C.tally(F[q][8:],k)
        return TI[h]
    for q,n in rk.items():C.add(tt(q,n))
    D0={}
    for row in (D/'residual_light_idempotent_distance_201.log').read_text().splitlines():
        p,i,r,s=map(int,row.split())
        if p==light:D0[i]=r
    for q,v in D0.items():C.add(ii(q,v))
    for k in range(15):
        if k==7:continue
        eq=True
        for a,b in reversed(list(zip(X[k][1:],X[k+1][1:]))):
            C.add(C.NEG(eq),C.NEG(a),b);eq=C.AND(eq,C.NEG(C.XOR(a,b)))
    N=0;pairfacts=Counter()
    for a,b in itertools.combinations(range(1,256),2):
        c=a^b
        u=rk[a]+rk[b]
        v=min(u-rank(M[a]+M[b]),u-rank(V[a]+V[b]))
        ub=u-2*v
        if rk[c]>=ub:continue
        C.add(tt(a,rk[a]+1),tt(b,rk[b]+1),tt(c,ub))
        pairfacts[(rk[a],rk[b],rk[c],ub)]+=1;N+=1
    print('exact tight-pair constraints',N,'types',len(pairfacts),flush=True)
    F0=get(name,2)
    for _,P in F0['full_rank_fano_planes']:
        a,b,c=P
        H=[C.NEG(C.OR(C.OR(u,v),w)) for u,v,w in zip(F[a],F[b],F[c])]
        C.add(C.NEG(C.tally(H,3)))
    F1=json.loads((D/(name+'_residual_nilpotent_pencil_windows.json')).read_text())[2]
    special=list(map(int,F1))
    C.add(C.tally([C.OR(x,y) for x,y in zip(F[special[0]],F[special[1]])],7))
    def match(a,u):
        ok=True
        for j,y in enumerate(a):ok=C.AND(ok,y if u>>j&1 else C.NEG(y))
        return ok
    for m in special:
        W0=F1[str(m)]['masks_s_mod_c']
        P0=[sum(((a&x).bit_count()%2)<<j for j,x in enumerate(J)) for a in range(1,256) if not (a&m).bit_count()%2 and sum((a&u).bit_count()%2 for u in W0)==16]
        assert len(P0)==2
        E=[C.OR(*(match(Z,p) for p in P0)) for Z in X]
        U=F[m];C.add(C.tally(U+U+E,12))
    More={q:tt(q,rk[q]+1) for q in rk}
    # All variable definitions needed by cuts are in the initial DIMACS.
    initial=len(C.clauses);print('vars',C.n,'clauses',initial,flush=True)
    s=Cadical195(bootstrap_with=C.clauses,with_proof=True)
    rng=random.Random(921071);t=time.monotonic();Z0={x:(span(V[x]),span(M[x])) for x in range(1,256)}
    cases=[];seen=set();bl=0;countneg=0
    for attempt in range(maxround):
        s.conf_budget(budget);z=s.solve_limited();stats=s.accum_stats()
        print('light',light,'case',attempt,'coverage result',z,'conflicts',stats['conflicts'],'sec',round(time.monotonic()-t,3),'lazy clauses',len(C.clauses)-initial,flush=True)
        if z is not True:break
        Y=set(i for i in s.get_model() if i>0);SV={i:i in Y for i in range(1,C.n+1)}
        U0=[sum(C.val(v,SV)<<j for j,v in enumerate(f)) for f in X];U=[solve(Winv,u) for u in U0]
        if tuple(U) in seen:raise ValueError('Lazy filter failed to remove prior witness')
        seen.add(tuple(U))
        K={q:[i for i,v in enumerate(U) if (q&v).bit_count()%2] for q in rk}
        Z={q for q,H in K.items() if len(H)==rk[q]}
        bad=set()
        for i in range(16):
            for m in range(2):
                D0=set(range(1,256));Q0=[]
                S0=[q for q in Z if i in K[q]];S0.sort(key=lambda q:rk[q])
                for q in S0:
                    N0=D0&Z0[q][m]
                    if N0!=D0:
                        D0=N0;Q0.append(q)
                    if not D0:
                        # Greedily make the core irredundant.
                        for j in range(len(Q0)-1,-1,-1):
                            A=set(range(1,256))
                            for k,q0 in enumerate(Q0):
                                if k!=j:A&=Z0[q0][m]
                            if not A:del Q0[j]
                        bad.add((m,tuple(Q0)))
                        break
        if bad:
            new=[]
            for m,Q0 in sorted(bad):
                for i in range(16):
                    old=len(C.clauses)
                    C.add(*[u for q in Q0 for u in (C.NEG(F[q][i]),More[q])])
                    new.extend(C.clauses[old:])
            s.append_formula(new)
            cases.append({'light':light,'codes':None,'tight_empty_domains':sorted(bad),'new_clause_count':len(new)})
            continue
        p=D/'fixed-code-candidates'/(name+'_paircut_search_'+str(light)+'_'+str(bl)+'.json')
        p.write_text(json.dumps({'masks':U,'provenance':'exact C-only necessary pair cuts'},separators=(',',':'))+'\n')
        hit,source,detail=solve_one(name,p,light,30000)
        if hit is True:return
        # Block a candidate even if unresolved for exploration, but track whether it is proven.
        if hit is False:countneg+=1
        z0=len(C.clauses)
        C.add(*[C.NEG(v) if C.val(v,SV) else v for f0 in X for v in f0])
        s.append_formula(C.clauses[z0:])
        cases.append({'light':light,'codes':U,'full_AB_result':hit,'proof_type':source,'detail':detail})
        bl+=1
    print('final code result',z if 'z' in locals() else None,'blocked concrete codes',bl,'individually excluded',countneg,flush=True)
    (D/(name+'_rank16_C_code_paircuts_'+str(light)+'.json')).write_text(json.dumps({'cases':cases,'result_final':z,'concrete_blocks':bl,'concrete_proven_negative':countneg,'clauses':len(C.clauses)},separators=(',',':'))+'\n')
    return z
if __name__=='__main__':main(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
