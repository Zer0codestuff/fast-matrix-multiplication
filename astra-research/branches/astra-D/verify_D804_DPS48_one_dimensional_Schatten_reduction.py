#!/usr/bin/env python3
"""Laurent degree certificate for the full-gauge Schatten minimization on DPS48."""
from pathlib import Path
src=Path('verify_D801_DPS48_full_orbit_Schatten_certificate.py').read_text().split('ranks=[]')[0]
exec(src)
K=unit(0)
K[0][3]=K[3][0]=1;K[1][2]=K[2][1]=-1
assert mm(K,K)==unit(1)
def sub(M,N):return add(M,scale(N,-1))
def scalar(M):return M==unit(tr(M)/4)
def isK(M):return M==scale(K,M[0][3])
def gram(M,s):return mm(M,T(M)) if s==0 else mm(T(M),M)
rr=[F(1,5),F(1,3),F(1,2),F(2,3),F(1),F(3,2),F(2),F(3),F(5)]
records=[]
for r in rr:
    c,d=(r+1/r)/2,(r-1/r)/2
    P=add(unit(c),scale(K,d)); Pi=add(unit(c),scale(K,-d))
    assert mm(P,Pi)==unit(1)
    co=(r*r+r**-2)/2
    allMom={}
    for i,tt in enumerate(bank):
        G=(mm(tt[0],Pi),mm(P,tt[1]),tt[2])
        for a in range(3):
            sq=tr(gram(tt[a],0))
            for s in range(2):
                V=scale(gram(G[a],s),1/sq)
                W=mm(V,V)
                n=tr(V)
                if i<32:
                    assert n==(1 if a==2 else co)
                    assert W==scale(V,n)
                else:
                    if a==2:
                        assert n==1 and W==scale(V,F(1,2))
                    else:
                        assert n==co and (n*n-tr(W))/2==(r**4+2)/16
                for k,d0 in enumerate([V,W]):
                    ky=(i>=32,a,s,k+1)
                    allMom[ky]=add(allMom.get(ky,unit(0)),d0)
    for k in [1,2]:
        for rank2 in [False,True]:
            assert all(scalar(allMom[rank2,a,s,k]) for a,s in [(0,0),(2,1),(1,1),(2,0)])
            resid=sub(allMom[rank2,1,0,k],allMom[rank2,0,1,k])
            assert isK(resid)
    records.append(dict(r=str(r),central_Laurent_linear_coefficient=str(sub(allMom[True,1,0,1],allMom[True,0,1,1])[0][3]),
                        central_Laurent_quadratic_coefficient=str(sub(allMom[True,1,0,2],allMom[True,0,1,2])[0][3])))
# The invariants just checked are Laurent-polynomial identities with exponents -4..4.
# Multiplying by r^4 gives degree <=8, so nine distinct exact nodes prove them.
# All-rank-one outgoing rays span each axis and their non-orthogonality graph is connected
# even under the central tilt: use only edges that cannot vanish as r varies over r>0.
def dot(a,b):return sum(u*v for u,v in zip(a,b))
def act(K,v):return [dot(u,v) for u in K]
gstats=[]
for mode in range(3):
    vs=[next(c for c in zip(*bank[i][mode]) if any(c)) for i in range(32)]
    adj=[[] for _ in vs]
    for i,j in product(range(32),repeat=2):
        a,b=dot(vs[i],vs[j]),dot(vs[i],act(K,vs[j])) if mode==1 else 0
        if a and abs(a)>=abs(b):
            adj[i].append(j)
    seen=set();todo=[0]
    while todo:
        i=todo.pop()
        if i not in seen:seen.add(i);todo.extend(adj[i])
    assert len(seen)==32 and fmpq_mat([[str(x) for x in v] for v in vs]).rank()==4
    gstats.append(dict(mode=mode,guaranteed_edges=sum(map(len,adj)),all_nodes_reached=len(seen)))
out=dict(rational_interpolation_nodes=records,max_Laurent_degree=4,
         rank1_graph_connectivity_uniform_tilt=gstats,
         exact_balance_scope='exterior moments scalar and middle moment along K for all Frobenius/Schatten p; every cohort separately',
         norm_weights='32×2sqrt(2)cosh(s) and 16×2^(1/p−1/2)*((exp(s)+2exp(−s))^(p/2)+exp(sp/2))^(2/p)')
Path('verify-D804-DPS48-one-dimensional-Schatten-reduction.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))
