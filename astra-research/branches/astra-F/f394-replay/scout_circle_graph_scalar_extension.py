from pathlib import Path
from itertools import product
import random,json
env={}
exec((Path(__file__).parent/'verify_circuit_nullity_tensor_compiler.py').read_text().split('checks=0;num=0')[0],env)
mt=[[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]; inv=(0,1,3,2)
def rank4(A):
    A=[list(x)for x in A];n=len(A);r=0
    H={}
    for row in A:
        for i in range(n):
            x=row[i]
            if not x:continue
            if i in H:row=[a^b for a,b in zip(row,mtrow(x,H[i]))]
            else:
                H[i]=mtrow(inv[x],row);r+=1;break
    return r
def mtrow(x,A):
    if x==1:return A
    R=mt[x];return [R[a] for a in A]
def best(M,p,best_known=None):
    n=len(M);rows=range(n);z=n if best_known is None else best_known;c=0
    for keep in range((1<<n)-1,0,-1):
        a=[i for i in rows if keep>>i&1]
        k=len(a)
        if n-k>=z:continue
        X=[[M[i]>>j&1 for j in a]for i in a]
        for ds in product(range(p),repeat=k):
            if p==2:
                e=env['rank2']([(M[i]^((d&1)<<i))&keep for d,i in zip(ds,a)])
            else:
                for i,d in enumerate(ds):X[i][i]=d
                e=rank4(X)
            c+=1
            if n-k+e<z:
                z=n-k+e
                if best_known is not None:return z,c,dict(support=a,diag=ds)
    return z,c,None
pr=[0]*6
for i in range(3):
    for j in range(3):
        if i!=j:
            pr[i]|=1<<j;pr[i+3]|=1<<(j+3)
    pr[i]|=1<<(i+3);pr[i+3]|=1<<i
m=best(pr,2)[0];m4=best(pr,4,m)[0]
assert (m,m4)==(4,3)
D=set();r=random.Random(394);C=0;hist={};first=None
for n,lim in [(5,30),(6,60),(7,60),(8,40)]:
    hist[n]=0
    for _ in range(lim):
        W=list(range(n))*2;r.shuffle(W);_,_,M=env['prepare']([W]);k=tuple(M)
        if k in D:continue
        D.add(k)
        z=best(M,2)[0]
        u,c,w=best(M,4,z);C+=c;hist[n]+=1
        if u<z:
            first=dict(word=W,adj=M,F2=z,F4_upper=u,witness=w);break
    if first:break
X=dict(status='COUNTEREXAMPLE' if first else 'BOUNDED_NO_COUNTEREXAMPLE',prism_guard=[m,m4],cases=hist,checked_F4_completions=C,first=first)
Path(__file__).with_name('extension_scout.json').write_text(json.dumps(X,indent=2)+'\n');print(json.dumps(X))

