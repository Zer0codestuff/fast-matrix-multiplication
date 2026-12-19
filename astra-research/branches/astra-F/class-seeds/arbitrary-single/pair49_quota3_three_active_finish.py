#!/usr/bin/env python3
"""Resolve 36 connected support candidates per mode for exactly three active."""
from pair49_shrink import *
def gen(S,F):
    m=F['mode'];C=[t[m] for t in S];L=defaultdict(list)
    for q,Y,u in F['bucket_entries']:L[u].append((q,Y))
    ct=Counter();out=[];seen=set()
    rk=lambda X:len(system_cols(X))
    for j,k,h,J,r in F['support_survivors']:
      I=list(bits(J))
      for U in product(*(L[u] for u in (j,k,h))):
        Q=[q for q,L in U]
        if len(set(Q))!=3 or not xor_words(Q):continue # quotient directions independent
        V=tuple(tuple(tuple(t) for t in Y) for q,Y in sorted(U))
        if V in seen:continue
        seen.add(V);ct['ambient_bucket_triples']+=1
        Y=sum(V,());k=len(Y)
        if k+1>len(I):continue
        R=[];p=0
        for g in V:
            R.append(((1<<len(g))-1)<<p);p+=len(g)
        W={i:sum((t[2]>>i&1)<<j for j,t in enumerate(Y)) for i in I}
        for n in range(k+1,len(I)+1):
          for O in combinations(I,n):
            if rk(C[i] for i in O)>k-3:continue
            ct['omits_corank4']+=1
            L0=R[:];rhs=[0]*3
            for i in O:
                if rk(L0+[W[i]])>len(L0):
                    L0.append(W[i]);rhs.append(C[i])
            if len(L0)!=k:continue
            U0=solve_system(L0,rhs,k)
            if U0 is None or not all(U0):continue
            ch={i:xor_words(U0[l] for l in bits(W[i])) for i in I}
            if {i for i in ch if ch[i]==C[i]}!=set(O):continue
            B=[]
            for (a,b,_),c in zip(Y,U0):
                t=[0]*3
                for j,v in enumerate((a,b,c)):t[(m+j+1)%3]=v
                B.append(tuple(t))
            for i,s in enumerate(S):
                u=list(s);u[m]^=ch.get(i,0)
                if u[m]:B.append(tuple(u))
            assert len(B)==49+k-n<=48
            B=tuple(sorted(B));z=residual(B,shape,goal)
            lift=member(system_cols(jacobian(B,shape)),z)
            out.append({'mode':m,'terms_mod2':B,'compatible_mod4':lift})
            ct['new_binary']+=1;ct['mod4']+=lift
    print(m,dict(ct),flush=True)
    return {'mode':m,'counts':ct,'candidates':out}
if __name__=='__main__':
    i=int(sys.argv[1]) if len(sys.argv)>1 else 0
    F=(P/'full_binary_rank49_population_flips.in').read_text().splitlines();S=[tuple(map(int,l.split())) for l in F[50*i+1:50*(i+1)]]
    V=json.loads((H/f'pair49_quota3_three_active_{i}.json').read_text())
    X=[gen(S,F) for F in V]
    (H/f'pair49_quota3_three_active_finish_{i}.json').write_text(json.dumps(X,separators=(',',':'))+chr(10))
