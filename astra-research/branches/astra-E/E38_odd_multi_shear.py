"""Exact shear crop followed by every available two-factor merge."""
from collections import Counter,defaultdict
from bisect import bisect_left
from fractions import Fraction as F
from pathlib import Path
from time import perf_counter
from itertools import product
import gzip,sys,json,hashlib
from merge_weighted_pairs_exact import load,read,normalize,norm
p=Path(__file__).resolve().parent

def run(path,ax,a,bs,write,merge=True):
    start=perf_counter();ax2=(ax-1)%3;ax1=(ax+1)%3
    with gzip.open(path,'rt') as f:
        h=load(f);S=[int(v) for v in h[0]];T=[read(L) for L in f]
    N=S[ax];d=N//2;x=d+a;Ydel=sorted(d+b for b in bs);YX=set(Ydel);assert x not in Ydel and x<N and max(Ydel)<N;R=[];K=[];Z=Counter();N1=list(S);N1[ax]-=len(Ydel)
    for k0,(w,E) in enumerate(T):
        H=[];z=[]
        for k,V in enumerate(E):
            if k not in (ax,ax2):H.append(V);continue
            M=defaultdict(int)
            if k==ax:
                for i,c in V:
                    j,l=divmod(i,S[ax1]);j=x if j in YX else j;M[(j-bisect_left(Ydel,j))*S[ax1]+l]+=c
            else:
                for i,c in V:
                    j,l=divmod(i,N)
                    if l not in YX:M[j*(N-len(Ydel))+l-bisect_left(Ydel,l)]+=c
            u0=tuple(sorted((i,c) for i,c in M.items() if c));A,h=norm(u0) if u0 else ((),0)
            if not A:z.append(k)
            H.append(A);w*=h
        if z:Z[tuple(z)]+=1;continue
        R.append((w,tuple(H)));K.append(k0)
    after=len(R);cnt=0
    while merge:
        found=False
        for k in range(3):
            u,v=(k+1)%3,(k+2)%3;G=defaultdict(list)
            for i,(w,F0) in enumerate(R):G[F0[u],F0[v]].append(i)
            if len(G)==len(R):continue
            found=True;U=[]
            for A,I in G.items():
                if len(I)==1:U.append(R[I[0]]);continue
                V=defaultdict(F)
                for i in I:
                    w,F0=R[i]
                    for j,c in F0[k]:V[j]+=w*c
                h,M=normalize({i:c for i,c in V.items() if c})
                if M:
                    Y=list(R[I[0]][1]);Y[k]=tuple(M);U.append((h,tuple(Y)))
            cnt+=len(R)-len(U);R=U
        if not found:break
    out=dict(source=Path(path).name,ori_size=S,after=N1,initial_rank=len(T),after_zero_rank=after,after_merge_rank=len(R),dropped=[[K,V] for K,V in sorted(Z.items())],axis=ax,kept=x,deleted=Ydel,runtime=perf_counter()-start)
    if write:
        f0=p/('x'.join(map(str,N1))+f'_m{len(R)}_Q_odd_LITA_E38-multishears.txt.gz');h=hashlib.sha256()
        with gzip.GzipFile(filename=str(f0),mode='wb',mtime=0,compresslevel=5) as f:
            def put(b):f.write(b);h.update(b)
            put(('FMMQ1 '+' '.join(map(str,(*N1,len(R))))+'\n').encode())
            for w,V in R:
                U=[w.numerator,w.denominator]
                for Q in V:U.extend([len(Q),*(c for s in Q for c in s)])
                put((' '.join(map(str,U))+'\n').encode())
        out.update(path=f0.name,sha256_uncompressed=h.hexdigest())
        tags=Path(str(path).removesuffix('.txt.gz')+'-tags.json')
        if cnt==0 and tags.exists():
            T0=json.loads(tags.read_text());assert len(T0)==len(T)
            Path(str(f0).removesuffix('.txt.gz')+'-tags.json').write_text(json.dumps([T0[k] for k in K])+'\n')
    (p/(Path(path).name.removesuffix('.txt.gz')+f'-E38-multishears-{ax}-{a}-'+','.join(map(str,bs))+'.json')).write_text(json.dumps(out,indent=2)+'\n');print(out,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),list(map(int,sys.argv[4].split(','))),'--write' in sys.argv,'--no-merge' not in sys.argv)
