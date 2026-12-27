#!/usr/bin/env python3
"""Exact controls: actual rational congruent barriers, physical retained
indices, nontrivial merge perturbations, output and query ledgers.
Small fixtures do not pretend to run the deliberately huge absolute caps."""
from fractions import Fraction as F
from collections import Counter
import itertools, json, math, random
count=Counter()
def check(label,test):
    assert test,label
    count[label]+=1
def zeros(n,m=None): return [[F(0)]*(n if m is None else m) for _ in range(n)]
def eye(n): return [[F(i==j) for j in range(n)] for i in range(n)]
def add(a,b): return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]
def scale(a,c): return [[c*x for x in r] for r in a]
def sub(a,b): return add(a,scale(b,-1))
def trans(a): return list(map(list,zip(*a)))
def mul(a,b):
    bt=trans(b)
    return [[sum((x*y for x,y in zip(r,s)),F(0)) for s in bt] for r in a]
def outer(x): return [[a*b for b in x] for a in x]
def tr(a): return sum(a[i][i] for i in range(len(a)))
def diag(x): return [[a if i==j else F(0) for j in range(len(x))] for i,a in enumerate(x)]
def inv(a):
    n=len(a); b=[list(r)+s for r,s in zip(a,eye(n))]
    for j in range(n):
        k=next(i for i in range(j,n) if b[i][j])
        b[j],b[k]=b[k],b[j]
        p=b[j][j]; b[j]=[v/p for v in b[j]]
        for k in range(n):
            if k!=j and b[k][j]:
                p=b[k][j]; b[k]=[x-p*y for x,y in zip(b[k],b[j])]
    return [r[n:] for r in b]
def psd(a,strict=False):
    a=[r[:] for r in a]
    while a:
        t=a[0][0]
        if t<0 or (strict and t==0): return False
        if not t:
            if any(a[0][1:]): return False
            a=[r[1:] for r in a[1:]]
        else:
            a=[[a[i][j]-a[i][0]*a[0][j]/t for j in range(1,len(a))] for i in range(1,len(a))]
    return True
def cov(xs,ws):
    a=zeros(len(xs[0]))
    for x,w in zip(xs,ws): a=add(a,scale(outer(x),w))
    return a
def ceil(x): return -(-x.numerator//x.denominator)
def inner(a,b): return tr(mul(a,b))
def dyadic_between(lo,hi):
    d=1
    while True:
        k=(lo*d).__floor__()+1
        if F(k,d)<hi: return F(k,d)
        d*=2

# Generalized-coordinate barrier test with exact local covariance and
# auxiliary last diagonal entry. Atom raw matrices are congruent to a_i a_i*.
def barrier(xs,ws,mu,rho):
    d=len(xs[0]); n=d+1; D=cov(xs,ws); t=tr(D)
    if not t: return [F(0)]*len(xs)
    R=add(D,scale(eye(d),mu)); M=[r+[F(0)] for r in R]+[[F(0)]*d+[t]]
    us=[]
    for x in xs:
        norm=sum(a*a for a in x); p=F(math.isqrt(norm.numerator),math.isqrt(norm.denominator))
        assert p*p==norm
        us.append(x+[p])
    atoms=[scale(outer(u),w/2) for u,w in zip(us,ws)]
    P=zeros(n)
    for a in atoms: P=add(P,a)
    K=inner(P,inv(M))
    check('normalized_P_and_metric',psd(sub(M,P)) and psd(M,True) and 0<K<=F(3,2))
    N=ceil(K/rho**2)
    U=scale(M,K); L=scale(M,-K); Z=zeros(n)
    h=[F(0)]*len(xs); du=rho+2*rho*rho; dl=rho-2*rho*rho
    for _ in range(N):
        fu=inner(P,inv(sub(U,Z))); fl=inner(P,inv(sub(Z,L)))
        check('initial_or_previous_potentials',fu<=1 and fl<=1)
        U=add(U,scale(P,du)); L=add(L,scale(P,dl))
        Bu=sub(U,Z); Bl=sub(Z,L)
        check('shifted_positive_walls',psd(Bu,True) and psd(Bl,True))
        Mu=inv(Bu); Ml=inv(Bl); Xu=mul(mul(Mu,P),Mu); Xl=mul(mul(Ml,P),Ml)
        denu=du*inner(P,Xu); denl=dl*inner(P,Xl)
        pu=inner(P,Mu); pl=inner(P,Ml)
        check('convex_trace_shift',fu-pu>=denu and pl-fl<=denl and pl<=2)
        u=[inner(a,Xu)/denu+inner(a,Mu) for a in atoms]
        l=[inner(a,Xl)/denl-inner(a,Ml) for a in atoms]
        check('literal_score_sums',sum(u)==1/du+pu and sum(l)==1/dl-pl and sum(l)>sum(u))
        i=next(i for i in range(len(xs)) if l[i]>u[i]>=0)
        tau=dyadic_between(1/l[i],1/u[i])
        check('strict_actual_update_interval',u[i]<1/tau<l[i])
        Z=add(Z,scale(atoms[i],tau)); h[i]+=tau
        check('actual_update_positive',psd(sub(U,Z),True) and psd(sub(Z,L),True))
        check('actual_update_potentials',inner(P,inv(sub(U,Z)))<=1 and inner(P,inv(sub(Z,L)))<=1)
    H=scale(Z,1/(N*rho)); gap=scale(M,3*rho)
    check('completed_additive_barrier',psd(add(sub(H,P),gap)) and psd(add(sub(P,H),gap)))
    out=[w*h_i/(N*rho) for w,h_i in zip(ws,h)]
    D1=cov(xs,out); err=sub(D1,D); tol=6*rho
    check('local_both_principal_blocks',psd(add(scale(R,tol),err)) and psd(sub(scale(R,tol),err)) and abs(tr(D1)-t)<=tol*t)
    check('literal_barrier_reweight',H==cov(us,[w/2 for w in out]))
    check('barrier_support',sum(w>0 for w in out)<=N)
    return out

RNG=random.Random(1611)
directions=[[F(1),F(0)],[F(0),F(1)],[F(3,5),F(4,5)],[F(-3,5),F(4,5)],[F(0),F(0)],[F(4,5),F(-3,5)]]
for j in range(5):
    xs=[directions[(i+j)%len(directions)] for i in range(3+j%3)]
    ws=[F(1+i%3,2) for i in range(len(xs))]
    barrier(xs,ws,F(2+j%2),F(1,8))

# Query-only merge example, with exact duplicate consolidation and harmless
# deliberate local reweightings to test nonzero (1) and (2) errors. The test
# compressor is a special exact compression on these duplicate-rich inputs,
# not a substitute for the universal barrier selection proved and tested above.
def merge_test(n,offset,leaf=4):
    xs=[directions[(i*i+3*i+offset)%6] for i in range(n)]
    A=[[sum(a*b for a,b in zip(x,y)) for y in xs] for x in xs]
    reads={}
    def read(i,j):
        k=tuple(sorted((i,j))); reads.setdefault(k,A[i][j]); return reads[k]
    def bankgram(s):
        return [[read(i,j) for j in s] for i in s]
    lam=F(1,32); eta=F(1,1024)
    def actual(w):
        return cov(xs,[w.get(i,F(0)) for i in range(n)])
    def original(idx):
        return actual({i:F(1) for i in idx})
    def compress(w,b,l):
        if not w:return {}
        ids=list(w); g=bankgram(ids); h={}
        for i,k in enumerate(ids):
            if g[i][i]==0:continue
            p=next(j for j in range(i+1) if g[i][i]+g[j][j]==2*g[i][j])
            root=ids[p]; h[root]=h.get(root,F(0))+w[k]
        factor=1+(-1 if l%2 else 1)*eta/2
        out={i:w*factor for i,w in h.items()}
        D=actual(w); D2=actual(out); E=sub(D2,D); B=add(D,scale(eye(2),lam*b))
        check('physical_merge_local_ridge_trace',psd(add(scale(B,eta),E)) and psd(sub(scale(B,eta),E)) and abs(tr(D2)-tr(D))<=eta*tr(D))
        return out
    nodes=[]
    for a in range(0,n,leaf):
        idx=list(range(a,min(a+leaf,n))); bankgram(idx); nodes.append((idx,{i:F(1) for i in idx}))
    p=1
    while p<len(nodes):p*=2
    nodes += [([],{})]*(p-len(nodes)); l=0
    while len(nodes)>1:
        l+=1; next_nodes=[]
        for (i,w),(j,z) in zip(nodes[::2],nodes[1::2]):
            ij=i+j; d={**w,**z}
            for a in w:
                for b in z: read(a,b)
            check('actual_merge_gram_present',all(tuple(sorted((a,b))) in reads for a in d for b in d))
            check('merge_trace_input',tr(actual(d))<=2*len(ij))
            h=compress(d,len(ij),l); b=lam*len(ij)
            C=add(original(ij),scale(eye(2),b)); H=add(actual(h),scale(eye(2),b))
            check('actual_hierarchical_ridge_trace',psd(sub(H,scale(C,(1-eta)**l))) and psd(sub(scale(C,(1+eta)**l),H)) and tr(actual(h))<=len(ij)*(1+eta)**l)
            next_nodes.append((ij,h))
        nodes=next_nodes
    idx,w=nodes[0]; before=len(reads); w=compress(w,n,l+1)
    check('root_recompression_no_queries',len(reads)==before)
    C=original(idx); S=actual(w); mu=lam*n; B=add(S,scale(eye(2),mu))
    check('root_ridge_comparison',psd(sub(B,scale(add(C,scale(eye(2),mu)),F(3,4)))))
    ids=list(w)
    if ids:
        cols=[[read(i,j) for j in ids] for i in range(n)]
        core=inv(add(bankgram(ids),diag([mu/w[j] for j in ids])))
        At=mul(mul(cols,core),trans(cols))
    else:At=zeros(n)
    V=trans(xs)
    E=sub(A,At); exact=scale(mul(mul(trans(V),inv(B)),V),mu)
    check('physical_nystrom_residual_identity',E==exact)
    check('physical_nystrom_psd_and_spectral_bound',psd(At) and psd(E) and psd(sub(scale(eye(n),4*mu),E)))
    check('physical_query_ledger',len(reads)<=n*20)
for n in [5,8,11,16,19,23,31]:
    for j in range(3):merge_test(n,j)

# Exact integer geometric schedule guards. Costs are literal capacities, for
# powers 2 and uneven n; check constants without real powers.
for eps in [F(1,8),F(1,23),F(1,159),F(1,1024)]:
    lam=eps/4; eta0=F(1,1024)
    s0=ceil(100/(lam*eta0**2))
    for L in [1,2,7,32,63,64,127,256]:
        leaves=2**(L-1)+1; n=s0*(leaves-1)+1; nodes=2**L
        low=F(1); high=F(1); s=s0; q=n*s0; work=n*s0**3
        for l in range(1,L+1):
            eta=eta0/2**(l//32); z=ceil(100/(lam*eta**2))
            check('schedule_literal_capacity',z==ceil(100/(lam*eta**2)) and z<=s0*2**(2*(l//32))+1)
            low*=1-eta;high*=1+eta
            q+=nodes//2**l*s*s
            work+=nodes//2**l*z**4
            s=z
        check('schedule_exact_summable_products',low*(1-eta0)>=F(3,4) and high<2)
        check('schedule_queries',q+n*s0<=12*n*s0)
        check('schedule_classical_work',work+s**4<=20*n*s0**3)
# Independent-set actual finite graphs, exact two-matrix transcript witness.
for n in range(2,11):
    for j in range(10):
        edges={e for e in itertools.combinations(range(n),2) if RNG.randrange(8)==0}
        I=max((s for k in range(n+1) for s in itertools.combinations(range(n),k) if not any(e in edges for e in itertools.combinations(s,2))),key=len)
        check('actual_independent_set_bound',len(I)*(n+2*len(edges))>=n*n)
        B=eye(n)
        for a,b in itertools.combinations(I,2):B[a][b]=B[b][a]=F(1)
        check('actual_same_transcript_psd',psd(B) and all(B[a][b]==0 for a,b in edges) and all(B[a][a]==1 for a in range(n)))
        check('actual_changed_eigenvalue',all(sum(B[a][b] for b in I)==len(I) for a in I))
print(json.dumps(dict(sorted(count.items())),indent=2))
