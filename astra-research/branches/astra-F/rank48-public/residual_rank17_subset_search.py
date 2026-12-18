#!/usr/bin/env python3
"""Exact local s-to-s-1 candidate pruning for the new residual rank17 binary scheme."""
from pathlib import Path
from residual_nilpotent_pencil_windows import D,prod,inv
from residual_structure import rank,xor_words
from find_rank3_completion import system,solve
from collections import Counter
import itertools,json,sys,random,time
def outer(a,b):
    return sum((b<<(8*i)) for i in range(8) if a>>i&1)
def comm_lb(Fs,S0,ub,rng,tests=24,fullmode=False):
    matrices=Fs
    m=len(matrices)
    if m<3:return 0
    n=len(matrices[0])
    def sm(k):return [xor_words(x[i] for j,x in enumerate(matrices) if k>>j&1) for i in range(n)]
    masks=list(range(1,1<<m));rng.shuffle(masks)
    tested=0;best=n
    for v in masks:
        A=sm(v)
        if rank(A)!=n:continue
        X=inv(A);AA=[prod(a,X) for a in matrices];tested+=1
        if ub==n and any(prod(x,x)!=x for x in AA):return n+1
        for a,b in itertools.combinations(AA,2):
            c=[u^v for u,v in zip(prod(a,b),prod(b,a))]
            r=rank(c);best=max(best,n+(r+1)//2)
            if best>ub:return best
        if tested>=tests:break
    return best if tested else (n+1 if fullmode and ub==n else 0)
def analyse(X,S,rng,test):
    A0=[[X[i][m] for i in S] for m in range(3)];P=[system(l) for l in A0]
    NS=[len(p) for p in P];ub=len(S)-1
    if max(NS)>ub:return 'span',max(NS),NS
    A=[[solve(system([v for v,a in K.values()]),x) for x in l] for K,l in zip(P,A0)]
    lo=max(NS)
    for k in range(3):
        m,n=(k+1)%3,(k+2)%3
        if NS[m]!=NS[n]:continue
        Fs=[]
        for i in range(NS[k]):
            Fs.append([xor_words(c for a,b,c in zip(A[k],A[m],A[n]) if a>>i&1 and b>>j&1) for j in range(NS[m])])
        lo=max(lo,comm_lb(Fs,A0,ub,rng,tests=test,fullmode=NS[k]==ub))
        if lo>ub:return 'commutator',lo,NS
    return 'unclosed',lo,NS
def main(name,path,lo,hi):
    R=json.loads(path.read_text());X=R['masks'];N=len(X);rng=random.Random(6521)
    pairs=[]
    for k in range(3):
        a,b=(k+1)%3,(k+2)%3
        pairs.append(rank([outer(t[a],t[b]) for t in X]))
    assert all(v==N for v in pairs)
    stats=[]
    for s in range(lo,hi+1):
        t=time.monotonic();ct=Counter();out=[]
        for S in itertools.combinations(range(N),s):
            kind,lb,d=analyse(X,S,rng,3 if s>=10 else 16)
            ct[kind]+=1
            if kind=='unclosed':out.append((S,lb,d))
        print('subset size',s,dict(ct),'elapsed',round(time.monotonic()-t,3),'first unclosed',out[:4],flush=True)
        stats.append({'subset_size':s,'counts':ct,'unclosed':out})
        (D/(name+'_rank17_flip_subsets_'+str(lo)+'_'+str(hi)+'.json')).write_text(json.dumps({'pair_product_spans':pairs,'checked':stats},separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1],Path(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
