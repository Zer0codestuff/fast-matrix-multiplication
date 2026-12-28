from itertools import product, permutations, combinations
from fractions import Fraction as F
from math import prod
import random,json
rng=random.Random(9212281240)
counts={}
def add(k,n=1):counts[k]=counts.get(k,0)+n
# Actual rational character tables and character tensor product couplings.
def charcheck(sz,table):
    g=sum(sz); nn=len(table); ds=[r[0] for r in table]
    assert sz[0]==1 and sum(d*d for d in ds)==g
    def inner(x,y):return F(sum(s*a*b for s,a,b in zip(sz,x,y)),g)
    assert all(inner(x,y)==(i==j) for i,x in enumerate(table) for j,y in enumerate(table))
    mult={}
    for i,j in product(range(nn),repeat=2):
        c=[x*y for x,y in zip(table[i],table[j])]
        for k,r in enumerate(table):
            u=inner(c,r)
            assert u.denominator==1 and u>=0
            mult[i,j,k]=int(u);add('character_tensor_multiplicities')
        assert sum(mult[i,j,k]*ds[k] for k in range(nn))==ds[i]*ds[j]
    b=max(ds); mu=[F(d*d,g) for d in ds]
    for i in range(nn): # Every fixed pi, not just maximal.
        for j in range(nn):
            probs=[F(mult[i,j,k]*ds[k],ds[i]*ds[j]) for k in range(nn)]
            assert sum(probs)==1
            for k,pr in enumerate(probs):
                if pr:assert ds[j]*ds[k]>=ds[i]; add('degree_product_guards')
                add('conditional_coupling_cells')
        for k in range(nn):
            marginal=sum(mu[j]*F(mult[i,j,k]*ds[k],ds[i]*ds[j]) for j in range(nn))
            assert marginal==mu[k];add('stationary_marginals')
    P=prod(d**(d*d) for d in ds)
    assert P**2>=b**g
    add('exact_entropy_max_guards')
    return ds,P,g
def tprod_tables(A,B):
    sz=[a*b for a in A[0] for b in B[0]]
    tab=[[x*y for x in ra for y in rb] for ra in A[1] for rb in B[1]]
    return sz,tab
C2=([1,1],[[1,1],[1,-1]])
S3=([1,3,2],[[1,1,1],[1,-1,1],[2,0,-1]])
D8=([1,1,2,2,2],[[1,1,a,b,a*b] for a,b in product((1,-1),repeat=2)]+[[2,-2,0,0,0]])
S4=([1,6,3,8,6],[[1,1,1,1,1],[1,-1,1,1,-1],[2,0,2,-1,0],[3,1,-1,0,-1],[3,-1,-1,0,1]])
V4=([1,1,1,1],[[1,a,b,a*b] for a,b in product((1,-1),repeat=2)])
tables=[('C2',C2),('S3',S3),('D8/Q8',D8),('S4',S4),('V4',V4),('C2xS3',tprod_tables(C2,S3)),('S3xD8',tprod_tables(S3,D8)),('S4xC2',tprod_tables(S4,C2)),('D8xD8',tprod_tables(D8,D8))]
info={name:charcheck(*T) for name,T in tables}
def restrictions(big,small,classmap):
    g=sum(big[0]); n=sum(small[0]); db=[r[0] for r in big[1]]; ds=[r[0] for r in small[1]]
    M=[]
    for r in big[1]:
        res=[r[j] for j in classmap]; m=[]
        for s in small[1]:
            z=F(sum(a*b*c for a,b,c in zip(small[0],res,s)),n)
            assert z>=0 and z.denominator==1;m.append(int(z))
        M.append(m)
    for i,row in enumerate(M):
        assert sum(x*d for x,d in zip(row,ds))==db[i]
        for j,z in enumerate(row):
            if z: assert ds[j]<=db[i]
            add('restriction_multiplicities')
    for j,d in enumerate(ds):
        assert sum(F(db[i]**2,g)*F(row[j]*d,db[i]) for i,row in enumerate(M))==F(d*d,n)
        add('restriction_stationarity')
    P=prod(d**(d*d) for d in db); Q=prod(d**(d*d) for d in ds)
    assert P**n>=Q**g;add('entropy_restrictions')
restrictions(S4,V4,(0,2,2,2))
restrictions(D8,C2,(0,1))
restrictions(S4,C2,(0,1))
restrictions(tprod_tables(S3,D8),D8,tuple(range(5)))
restrictions(tprod_tables(D8,D8),D8,tuple(range(5)))
# Actual finite group tables. identity is index 0.
def permgroup(n,predicate=None):
    G=[p for p in permutations(range(n)) if predicate is None or predicate(p)]
    idx={x:i for i,x in enumerate(G)}
    return [[idx[tuple(a[b[i]] for i in range(n))] for b in G] for a in G]
def dihedral(n):
    E=list(product((0,1),range(n)));ix={x:i for i,x in enumerate(E)}
    return [[ix[(s^t,(a+(-1 if s else 1)*b)%n)] for t,b in E] for s,a in E]
def quaternion():
    # 0..3 = +1,+i,+j,+k; 4..7 = their negatives.
    basis=[[(0,1),(1,1),(2,1),(3,1)],[(1,1),(0,-1),(3,1),(2,-1)],[(2,1),(3,-1),(0,-1),(1,1)],[(3,1),(2,1),(1,-1),(0,-1)]]
    M=[]
    for i in range(8):
        r=[]
        for j in range(8):
            k,s=basis[i%4][j%4]
            s*=(-1 if i>=4 else 1)*(-1 if j>=4 else 1)
            r.append(k+(4 if s<0 else 0))
        M.append(r)
    return M
def cyclic(n):return [[(a+b)%n for b in range(n)] for a in range(n)]
def gprod(A,B):
    n=len(B);m=len(A)
    return [[A[i//n][j//n]*n+B[i%n][j%n] for j in range(m*n)] for i in range(m*n)]
def invs(M):return [r.index(0) for r in M]
def qset(M,I,S):return {M[a][I[b]] for a in S for b in S}
def cosets(M,H):
    left=set(range(len(M))); out=[]
    while left:
        x=min(left); S={M[h][x] for h in H}
        assert S<=left
        out.append(S);left-=S
    return out
def check_tpp(M,I,A,B,C):
    QA,QB,QC=[qset(M,I,X) for X in (A,B,C)]
    if (QA&QB)!={0} or (QA&QC)!={0} or (QB&QC)!={0}: return False
    return all(M[a][b] not in {I[c] for c in QC if c} for a,b in product(QA,QB))
def subgroups(M,I):
    n=len(M)
    if n<=8:
        out=[]
        for mask in range(1<<(n-1)):
            H={0}|{i+1 for i in range(n-1) if mask>>i&1}
            if all(I[h] in H for h in H) and all(M[a][b] in H for a,b in product(H,repeat=2)):
                out.append(H)
        return out
    # exact cyclic/commuting generated subgroups, no assertion abelian maximal.
    out=[{0}]
    for a in range(n):
        S={0,a}
        while True:
            T=S|{M[x][a] for x in S}
            if S==T:break
            S=T
        out.append(S)
    for a,b in combinations(range(n),2):
        if M[a][b]!=M[b][a]:continue
        S={0,a,b}
        while True:
            T=S|{M[x][y] for x in S for y in (a,b)}
            if S==T:break
            S=T
        out.append(S)
    return out
def check_conv(M,I,A,B,C):
    # literal group coefficient reduction on ordinary box.
    x= [0]*len(M); y=[0]*len(M); p=11
    aa=list(A);bb=list(B);cc=list(C)
    X=[[rng.randrange(p) for _ in bb] for _ in aa]
    Y=[[rng.randrange(p) for _ in cc] for _ in bb]
    for i,a in enumerate(aa):
        for j,b in enumerate(bb):x[M[I[a]][b]]=X[i][j]
    for j,b in enumerate(bb):
        for k,c in enumerate(cc):y[M[I[b]][c]]=Y[j][k]
    z=[0]*len(M)
    for i,v in enumerate(x):
        if not v:continue
        for j,w in enumerate(y):
            z[M[i][j]]=(z[M[i][j]]+v*w)%p
    for i,a in enumerate(aa):
        for k,c in enumerate(cc):
            assert z[M[I[a]][c]]==sum(X[i][j]*Y[j][k] for j in range(len(bb)))%p
            add('literal_convolution_outputs')
def check_groups(group_name,M,info_name=None):
    n=len(M); I=invs(M); H=max((S for S in subgroups(M,I) if all(M[a][b]==M[b][a] for a,b in product(S,repeat=2))),key=len)
    cos=cosets(M,H); m=len(cos)
    assert all(len(S)==len(H) for S in cos)
    if info_name is not None:
        ds,P,g=info[info_name];assert g==n
        assert P**12>=m**n;add('abelian_index_entropy_guards')
    sets=[{0}|{i+1 for i in range(n-1) if mask>>i&1} for mask in range(1<<(n-1))] if n<=8 else [{0}|set(rng.sample(range(1,n),rng.randrange(0,min(n,6)))) for _ in range(100)]
    qs=[qset(M,I,S) for S in sets]; nq=len(sets)
    valid_pairs=[[j for j in range(nq) if qs[i]&qs[j]=={0}] for i in range(nq)]
    tested=0;good=0
    for i in range(nq):
        for j in valid_pairs[i]:
            for k in valid_pairs[j]:
                if qs[i]&qs[k]!={0}:continue
                tested+=1
                A,B,C=sets[i],sets[j],sets[k]
                if not check_tpp(M,I,A,B,C):continue
                good+=1;V=len(A)*len(B)*len(C);D=max(len(A)*len(B),len(B)*len(C),len(A)*len(C))
                assert n>=D
                U=[]
                for S in (A,B,C):
                    J=max((S&Q for Q in cos),key=len);o=next(iter(J))
                    J={M[a][I[o]] for a in J}
                    assert J<=H and len(J)*m>=len(S)
                    U.append(J)
                assert check_tpp(M,I,*U)
                products={M[M[a][b]][c] for a,b,c in product(*U)}
                assert len(products)==prod(map(len,U)) and V<=n*m*m
                if info_name is not None:assert (n**n)*(P**24)>=V**n
                add('coset_volume_guards')
                if good<=25 or (good%50==0):check_conv(M,I,A,B,C)
    assert good>0
    add('tpp_candidate_triples',tested);add('valid_tpp_triples',good);add('group_tables')
check_groups('C4',cyclic(4))
check_groups('S3',permgroup(3),'S3')
check_groups('D8',dihedral(4),'D8/Q8')
check_groups('Q8',quaternion(),'D8/Q8')
check_groups('S4',permgroup(4),'S4')
check_groups('C2xS3',gprod(cyclic(2),permgroup(3)),'C2xS3')
# Exact cost ledger via 96th powers (x>=y^1/96 comparisons).
for a,b,c in product(range(1,10),repeat=3):
    V=a*b*c;D=max(a*b,b*c,a*c);k=min(a,b,c)
    for g in (D, D+1, 2*D, V, V+1):
        # [g max(1,(V/g)^(1/96))]^96
        assert g**96*max(F(1),F(V,g))>=D**96*k
        add('moment_cost_guards')
    # Individual panel volume coefficient; raised to 96th power.
    for K in (k,k+1,2*k,k+5):
        assert F(1,k**95)>=F(1,K**95)
        add('box_cover_guards')
print(json.dumps(counts,sort_keys=True,indent=2))
