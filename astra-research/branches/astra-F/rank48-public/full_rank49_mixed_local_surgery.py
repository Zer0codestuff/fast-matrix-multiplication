#!/usr/bin/env python3
"""Binary lower bounds and candidate mining for mixed frozen/residual subsets of the integral rank49."""
from residual_rank17_subset_search import *
from residual_rank17_saturated_pencil_exact import precise
from pathlib import Path
from collections import defaultdict
def circuits(A):
    r=[]
    for i,j in itertools.combinations(range(len(A)),2):
        if A[i]==A[j]:r.append((1<<i)|(1<<j))
    P=defaultdict(list)
    for i,j in itertools.combinations(range(len(A)),2):P[A[i]^A[j]].append((1<<i)|(1<<j))
    for k,x in enumerate(A):
        for v in P[x]:
            if not v>>k&1:r.append(v|1<<k)
    for L in P.values():
        for a,b in itertools.combinations(L,2):
            if not a&b:r.append(a|b)
    return sorted(set(r),key=lambda q:(q.bit_count(),q))
def mask(f):return sum((a%2)<<i for i,a in enumerate(f))
def fastprec(F):
    d=len(F);n=len(F[0]);Q=[mx(F,x) for x in range(1<<d)]
    r=[rank(f) for f in Q]
    n_v={}
    for v in range(1,1<<d):
        p=-sum(r[x]*(-1)**((v&x).bit_count()%2) for x in range(1<<d))
        q0=1<<(d-1)
        if p%q0 or p<0:return 'nonintegral Walsh rank weights',None
        if p:n_v[v]=p//q0
    return 'unclosed',None
def check(T,S,rng):
    A0=[[T[i][m] for i in S] for m in range(3)];P=[system(l) for l in A0]
    NS=[len(p) for p in P];ub=len(S)-1
    if max(NS)>ub:return 'span',max(NS),NS
    A=[[solve(system([v for v,a in K.values()]),x) for x in l] for K,l in zip(P,A0)]
    lo=max(NS)
    for k in range(3):
        i,j=(k+1)%3,(k+2)%3
        if NS[i]!=NS[j]:continue
        Fs=[]
        for v in range(NS[k]):
            Fs.append([xor_words(z for x,y,z in zip(A[k],A[i],A[j]) if x>>v&1 and y>>w&1) for w in range(NS[i])])
        if NS[i]==ub:
            col,rep=fastprec(Fs)
            if col=='nonintegral Walsh rank weights':return 'Walsh',ub+1,NS
        else:
            lo=max(lo,comm_lb(Fs,A0,ub,rng,tests=2))
            if lo>ub:return 'commutator',lo,NS
    return 'unclosed',lo,NS
def mx(F,x):return [xor_words(y[i] for j,y in enumerate(F) if x>>j&1) for i in range(len(F[0]))]
def main(path,maxs):
    J=json.loads(path.read_text());T=[[mask(f) for f in t] for t in J['factors']]
    N=len(T);g=sum(1<<i for i in J['frozen_ids']);h=((1<<N)-1)^g
    def oo(a,b):return sum(b<<(16*i) for i in range(16) if a>>i&1)
    pairs=[]
    for m in range(3):pairs.append(rank([oo(a[(m+1)%3],a[(m+2)%3]) for a in T]))
    assert all(v==N for v in pairs)
    C=[circuits([t[m] for t in T]) for m in range(3)]
    print('circuit counts',[[sum(x.bit_count()==k for x in z) for k in (2,3,4)] for z in C],flush=True)
    U=set()
    for c0,c1 in itertools.product(C[0],C[1]):
        t=c0|c1
        if t.bit_count()>maxs:continue
        for c2 in C[2]:
            r=t|c2
            if (r&g) and (r&h) and r.bit_count()<=maxs:U.add(r)
    print('candidate mixed circuit unions',Counter(x.bit_count() for x in U),flush=True)
    out=[];ct=Counter();rng=random.Random(58273)
    for r in sorted(U,key=lambda x:(x.bit_count(),x)):
        S=[i for i in range(N) if r>>i&1]
        z,lb,d=check(T,S,rng);ct[len(S),z]+=1
        if z=='unclosed':out.append((S,lb,d))
    print(ct,'small unclosed',out[:12],flush=True)
    p=D/('full_rank49_mixed_local_surgery_supto'+str(maxs)+'.json')
    p.write_text(json.dumps({'pair_product_span':pairs,'counts':[[k,z,v] for (k,z),v in sorted(ct.items())],'unclosed':out},separators=(',',':'))+'\n')
if __name__=='__main__':main(Path(sys.argv[1]),int(sys.argv[2]))
