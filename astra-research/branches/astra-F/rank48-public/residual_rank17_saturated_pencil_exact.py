#!/usr/bin/env python3
"""Complete rank-n criterion for a binary d×n×n pencil, including no invertible F2 slice."""
from residual_rank17_subset_search import *
from residual_structure import mat_trans
from math import gcd
def span(B):
    K={0}
    for b in B:K|={x^b for x in K}
    return K
def mx(F,x):
    return [xor_words(y[i] for j,y in enumerate(F) if x>>j&1) for i in range(len(F[0]))]
def precise(F):
    d=len(F);n=len(F[0]);Q=[mx(F,x) for x in range(1<<d)]
    r=[rank(f) for f in Q]
    n_v={}
    for v in range(1,1<<d):
        p=-sum(r[x]*(-1)**((v&x).bit_count()%2) for x in range(1<<d))
        q0=1<<(d-1)
        if p%q0 or p<0:return 'nonintegral Walsh rank weights',None
        if p:n_v[v]=p//q0
    if sum(n_v.values())!=n:return 'Walsh weight total different from n',None
    K=[span(mat_trans(A)) for A in Q]
    Bs={}
    B=[];block=[]
    for v,m in n_v.items():
        L=set(range(1<<n))
        for x,S in enumerate(K):
            if (v&x).bit_count()%2:L.intersection_update(S)
        K0=system(sorted(L))
        if len(K0)!=m:return 'wrong common column intersection dimension',None
        A=[x for x,c in K0.values()];Bs[v]=A
        block.extend([v]*len(A));B.extend(A)
    if len(system(B))!=n:return 'intersections are not a direct sum',None
    K0=system(B);Proj={}
    for v,A in Bs.items():
        O=[xor_words(b for i,b in enumerate(B) if block[i]==v and solve(K0,1<<j)>>i&1) for j in range(n)]
        V=None
        for x,M in enumerate(Q):
            Qp=[xor_words(u for j,u in enumerate(O) if c>>j&1) for c in mat_trans(M)]
            if (v&x).bit_count()%2:
                if V is None:V=Qp
                elif V!=Qp:return 'projected slice not constant on an active class',None
            elif any(Qp):return 'projected slice nonzero on inactive class',None
        if rank(V)!=n_v[v]:return 'component rank incorrect',None
        Proj[v]=mat_trans(V)
    assert all([xor_words(M[i] for v,M in Proj.items() if (v&x).bit_count()%2) for i in range(n)]==A for x,A in enumerate(Q))
    return 'verified rank n',Proj
def detail(X,S):
    A0=[[X[i][m] for i in S] for m in range(3)]
    BK=[[v for v,a in system(t).values()] for t in A0]
    NS=list(map(len,BK));ub=len(S)-1
    A=[[solve(system(u),x) for x in l] for u,l in zip(BK,A0)]
    for k in range(3):
        m,n=(k+1)%3,(k+2)%3
        if NS[m]!=ub or NS[n]!=ub:continue
        F=[[xor_words(c for a,b,c in zip(A[k],A[m],A[n]) if a>>i&1 and b>>j&1) for j in range(NS[m])] for i in range(NS[k])]
        v,M=precise(F)
        if M is None:return v,None
        # Construct exact projected rank-n terms, then embed the basis back.
        R=[]
        for c,P in M.items():
            B=[b for b,u in system(mat_trans(P)).values()]
            B0=system(B)
            Q=[solve(B0,u) for u in mat_trans(P)]
            for j,a in enumerate(B):
                b=sum((y>>j&1)<<i for i,y in enumerate(Q))
                r=[0]*3
                for ii,uu in ((k,c),(m,a),(n,b)):r[ii]=xor_words(y for jj,y in enumerate(BK[ii]) if uu>>jj&1)
                R.append(r)
        assert len(R)==ub
        assert all(sum((u>>i&1)*(v>>j&1)*(w>>k&1) for u,v,w in R)%2==sum((u>>i&1)*(v>>j&1)*(w>>k&1) for u,v,w in (X[a] for a in S))%2 for i,j,k in itertools.product(range(8),repeat=3))
        return 'verified rank n',R
    return 'not a saturated pencil',None
def main(name,path,lo,hi):
    R=json.loads(path.read_text());X=R['masks'];data=json.loads((D/(name+'_rank17_flip_subsets_'+str(lo)+'_'+str(hi)+'.json')).read_text())
    out=[]
    for t in data['checked']:
        M=Counter();rec=[]
        for S,lb,dd in t['unclosed']:
            a,w=detail(X,S)
            M[a]+=1
            if a in ('verified rank n','not a saturated pencil'):rec.append({'subset':S,'dims':dd,'result':a,'replacement':w})
            if w:
                all0=[a for i,a in enumerate(X) if i not in S]+w
                print('VERIFIED RESIDUAL RANK16',S,all0,flush=True)
                (D/(name+'_residual_rank16_binary_verified_subset.json')).write_text(json.dumps({'rank':16,'masks':all0,'local_subset':S},separators=(',',':'))+'\n')
        print('subset',t['subset_size'],M,flush=True)
        out.append({'subset_size':t['subset_size'],'counts':M,'survivors':rec})
    (D/(name+'_rank17_saturated_pencil_'+str(lo)+'_'+str(hi)+'.json')).write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1],Path(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
