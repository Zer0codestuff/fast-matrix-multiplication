#!/usr/bin/env python3
"""All two binary flips after a split, with carry-containment and full replay of survivors."""
from split_incident_flip import *
from collections import Counter,defaultdict
def main(n):
    S=read(n);assert all(len({x[m] for x in S})==47 for m in range(3))
    R=residual(S,shape,goal);Q=BinaryQuotient.build(jacobian(S,shape),4096,R);d=len(Q.free)
    rng=Random(47100848);D0=[rng.getrandbits(d) for _ in range(160)]
    proj=lambda x:sum(((x&y).bit_count()%2)<<j for j,y in enumerate(D0))
    M=[proj(x) for x in Q.q];rhs=proj(Q.target)
    assert rhs and rhs==xor_words(M[i] for i in bits(R))
    @lru_cache(maxsize=None)
    def line(mode,a,b):
        ind=[i for i in range(3) if i!=mode];L=[]
        for i in range(16):
            p=[0]*3;p[mode]=1<<i;p[ind[0]]=a;p[ind[1]]=b
            L.append(xor_words(M[k] for k in bits(rank1(*p,shape))))
        return tuple(L)
    def get(mode,T):return line(mode,*(T[m] for m in range(3) if m!=mode))
    candidates=[];ct=Counter();exact=[];t0=time.monotonic();Gseen=set()
    for j,k,f in product(range(47),range(47),range(3)):
        if j==k:continue
        d=S[k][f]
        if d==S[j][f]:continue
        A=list(S[j]);B=list(S[j]);A[f]=d;B[f]^=d;G=list(S)+[B];G[j]=A
        for p in (i for i in range(3) if i!=f):
            q=3-f-p;C=list(A);C[p]=S[k][p]
            F=flip(G,j,k,f,p)
            if any(not all(x) for x in F):continue
            assert len({tuple(x) for x in F})==48
            L=get(p,A)+get(q,A)+get(f,C);ct['first']+=1
            buckets=[defaultdict(list) for _ in range(3)]
            for z,t in enumerate(F):
                for m,y in enumerate(t):buckets[m][y].append(z)
            for m,D in enumerate(buckets):
                for ix in D.values():
                    for x,y in combinations(ix,2):
                        for b in (a for a in range(3) if a!=m):
                            ct['second_paths']+=1
                            c=3-m-b;E=list(F[x]);E[b]=F[y][b]
                            FF=flip(F,x,y,m,b)
                            if any(not all(t) for t in FF):
                                ct['second_zero']+=1;continue
                            if len({tuple(t) for t in FF})!=48:
                                ct['second_repeat']+=1
                                assert xor_words(rank1(*t,shape) for t in FF)==goal
                                raise RuntimeError(('rank <=46 candidate',n,FF))
                            # Dedupe literal 48-term sets; each retains one valid spanning proof.
                            hh=tuple(sorted(t[0]+(t[1]<<16)+(t[2]<<32) for t in FF))
                            if hh in Gseen:
                                ct['duplicates']+=1;continue
                            Gseen.add(hh);ct['distinct_tested']+=1
                            P=system_cols(L+get(m,E))
                            if ct['distinct_tested'] in (1,43,1176,10000):
                                re=residual(FF,shape,goal);J=list(jacobian(FF,shape))
                                assert member(P,xor_words(M[i] for i in bits(re^R)))
                                assert all(member(P,xor_words(M[i] for i in bits(t))) for t in J)
                            if not member(P,rhs):continue
                            path=(j,k,f,p,x,y,m,b);candidates.append(path)
                            J=list(jacobian(FF,shape));rhs0=residual(FF,shape,goal)
                            if member(system_cols(J),rhs0):exact.append({'split_flips':path,'terms_mod2':FF})
    out={'counts':ct,'compatible_compressed':candidates,'compatible_exact_mod4_shape':exact,'seconds':time.monotonic()-t0}
    p=H/f'{n}_split_two_flips.json';p.write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(n,dict(ct),'candidates',len(candidates),'full mod4',len(exact),'seconds',round(out['seconds'],1),flush=True)
if __name__=='__main__':main(sys.argv[1])
