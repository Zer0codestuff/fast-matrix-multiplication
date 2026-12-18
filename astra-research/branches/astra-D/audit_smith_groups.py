"""Exact local Smith deficits and packing census for same-factor groups of Wells 313."""
from fractions import Fraction as F
import collections,json,itertools,math
from pathlib import Path
import numpy as np
from verify_tensor import read
from invariant_gauge import val3
from next_double_flip import primitive, relate

def norms(terms):
    out=[]
    for w,*fs in terms:
        a=[]
        for q in fs:
            p,z=primitive(q)
            a.append(p);w*=z
        out.append((w,tuple(a)))
    return out

def valuations(A,p,depth,reverse):
    # Local Smith diagonal: every operation uses a unit modulo the current power,
    # and divisions by p are only applied once the full residual block is divisible.
    mod=p**depth
    A=(A[::-1,::-1] if reverse else A).astype(np.int64)%mod
    lev=0;vals=[]
    while A.size and lev<depth:
        nr=np.any(A%p,axis=1)
        if not np.any(nr):
            A//=p;mod//=p;lev+=1;continue
        i=int(np.flatnonzero(nr)[0])
        j=int(np.flatnonzero(A[i]%p)[0])
        A[[0,i],:]=A[[i,0],:];A[:,[0,j]]=A[:,[j,0]]
        v=pow(int(A[0,0]),-1,mod)
        A=(A[1:,1:]-A[1:,0,None]*(A[0,None,1:]*v%mod))%mod
        vals.append(lev)
    return vals
def rational_rank_sparse(S):
    basis={}
    for col in zip(*S):
        v={i:x for i,x in enumerate(col) if x}
        while v:
            a=min(v);z=v[a]
            if a not in basis:
                basis[a]={i:x/z for i,x in v.items()};break
            for i,b in basis[a].items():
                q=v.get(i,0)-z*b
                if q:v[i]=q
                else:v.pop(i,None)
    return len(basis)
def aggregate(T,I,q,nv,nw):
    v,w=(q+1)%3,(q+2)%3
    S=[[F(0)]*nw for _ in range(nv)]
    for i in I:
        weight,f=T[i]
        for j,a in f[v]:
            for k,b in f[w]:
                S[j][k]+=weight*a*b
    return S
def report(d,terms):
    m,n,p=d;N=(m*n,n*p,p*m)
    T=norms(terms);allgroups=[]
    for q in range(3):
        G=collections.defaultdict(list)
        for i,(w,fs) in enumerate(T):G[fs[q]].append(i)
        v,w=(q+1)%3,(q+2)%3
        for I in G.values():
            if len(I)<2:continue
            S=aggregate(T,I,q,N[v],N[w]);D=math.lcm(*(x.denominator for r in S for x in r))
            P=np.asarray([[int(x*D) for x in r] for r in S],dtype=np.int64)
            a=valuations(P,3,7,False);b=valuations(P,3,7,True)
            assert a==b and len(a)==rational_rank_sparse(S)
            new=[x-val3(F(D)) for x in a];old=[val3(T[i][0]) for i in I]
            lc=sum(x<0 for x in old)-sum(x<0 for x in new)
            ld=sum(max(0,-x) for x in old)-sum(max(0,-x) for x in new)
            assert lc>=0 and ld>=0
            allgroups.append(dict(ids=I,axis=q,old=old,new=new,count_saved=lc,deficit_saved=ld,
                                  count_blocks=len(I),rank=len(new)))
    return allgroups,T,N

B='../../../.local/ref/matmul/7x7x9_m313_Q.json'
A='../astra-A/FMM-A26-313-smith-integrality-scheme.json'
d,bb,r,l,h=read(B);da,ta,ra,la,ha=read(A);assert da==d
G,T,n=report(d,bb);H,V,m=report(d,ta)
a=[i for i in range(len(T)) if T[i]!=V[i]]
assert a==[10,304] and n==m
assert T[10][1][2]==T[304][1][2]==V[10][1][2]==V[304][1][2]
assert aggregate(T,a,2,n[0],n[1])==aggregate(V,a,2,n[0],n[1])
def summary(K):
 return dict(num_groups=len(K),group_sizes=dict(collections.Counter(len(x['ids']) for x in K)),
             improving_count=[r for r in K if r['count_saved']],improving_deficit=[r for r in K if r['deficit_saved']],
             rank_drop=[r for r in K if r['rank']<len(r['ids'])])
out=dict(wells_sha=h,A26_sha=ha,A26_changed_terms=a,wells=summary(G),A26=summary(H),wells_rows=G,A26_rows=H)
with Path('audit_smith_groups_result.json').open('x') as q:json.dump(out,q,indent=2);q.write('\n')
print(json.dumps({k:v for k,v in out.items() if not k.endswith('_rows')}))
