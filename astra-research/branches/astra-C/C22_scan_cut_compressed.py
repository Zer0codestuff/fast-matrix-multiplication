"""Wide seventh/eighth follow-up cuts using only a finite-field projection in the scout."""
from collections import Counter,defaultdict
from pathlib import Path
import sys,json
import numpy as np
from C22_pair_optimize import BASE,wire_read
from C22_sparse_late_cut import exact_cut
from lita_exact_block_rank import write

P=65521;IR=np.zeros(P,dtype=np.int64);IR[1]=1
for j in range(2,P):IR[j]=P-(P//j)*IR[P%j]%P

def matrix(R,ax,shape):
    n,m=shape;N=len(R);lens=np.fromiter((len(r[ax+1])//2 for r in R),np.int64,N);I=np.repeat(np.arange(N),lens);
    K=np.concatenate([np.array(r[ax+1][::2],dtype=np.int64) for r in R]);Q=np.concatenate([np.array(r[ax+1][1::2],dtype=np.int64)%P for r in R]);
    u,v=K//m,K%m;MM=[]
    for q in (u,v):
        u0=np.full(N,10**9,dtype=np.int64);u1=np.full(N,-1,dtype=np.int64);np.minimum.at(u0,I,q);np.maximum.at(u1,I,q);MM.append(np.where(u0==u1,u0,-1))
    rng=np.random.default_rng(7633+ax);B=rng.integers(0,P,size=(n*m,4),dtype=np.int64);projection=np.zeros((N,4),dtype=np.int64);np.add.at(projection,I,Q[:,None]*B[K]);
    return I,u,v,Q,MM,projection%P

def scout(S,ax,q,side,ds,extended=0):
    x,y=(ax-1)%3,ax;iy=0;ix=1
    if side=='col':x,y=y,x;iy=1;ix=0
    I,U,V,W,MM,B=S[y];_,_,_,_,D,_=S[x];alive=D[ix]!=q;U,V=(U,V) if iy==0 else (V,U);xy=ds[(ax+1)%3] if iy==0 else ds[(ax-1)%3];
    H=np.zeros((len(alive),xy),dtype=np.int64);F=(U==q);H[I[F],V[F]]=W[F];K=np.concatenate((H,B.copy()),axis=1);past=[];
    direct=np.flatnonzero(~alive&(H!=0).any(axis=1));rng=np.random.default_rng(6619+extended);G=rng.integers(0,P,size=(xy+4,2),dtype=np.int64);
    if extended:direct=rng.permutation(direct)
    for z in range(xy):
        free=(K[:,:xy]!=0).any(axis=1);early=direct[free[direct]]
        if len(early):p=int(early[0]);
        else:
            index=np.flatnonzero(free);assert len(index);V0=K[index];V=np.argmax(V0!=0,axis=1);w=IR[V0[np.arange(len(V)),V]];SG=((V0@G%P)*w[:,None])%P;X=SG[:,0]*P+SG[:,1];
            sig,back=np.unique(X,return_inverse=True);ons=np.bincount(back,weights=alive[index].astype(np.int64));offs=np.bincount(back);scale=2*len(index)+1
            best=int(np.argmax(scale*ons+offs));p=int(index[np.flatnonzero(back==best)[0]])
        j=int(np.flatnonzero(K[p,:xy])[0]);assert K[p,j];v=K[p].copy()*IR[K[p,j]]%P;K=(K-K[:,[j]]*v)%P;past.append(p)
    active=alive&(K!=0).any(axis=1);return int(active.sum()),past

def run(path,count,variants):
    ds,R=wire_read(path);S=[matrix(R,a,(ds[a],ds[(a+1)%3])) for a in range(3)];N=len(R);configs=[];top=[]
    for a in range(3):
        for q in range(ds[a]):
            configs.extend([(int((S[(a-1)%3][4][1]==q).sum()),a,q,'row'),(int((S[a][4][0]==q).sum()),a,q,'col')]);
    # Distinct geometry receives pilot slots regardless of direct-death score.
    configs.sort(reverse=True);selected=set(configs[:count]);
    for a in range(3):
        for side in ('row','col'):
            selected.update([z for z in configs if z[1]==a and z[3]==side][:2])
    for v,a,q,s in sorted(selected,reverse=True):
        for z in range(variants):
            x,p=scout(S,a,q,s,ds,z);top.append((x,a,q,s,z,p,v));print('candidate',x,a,q,s,z,v,flush=True)
    best={};out=[]
    for x,a,q,s,z,p,v in sorted(top):
        if a in best and x>best[a]:continue
        T,ids,b0,b1=exact_cut(ds,R,a,q,s,p);assert len(T)>=x,(x,len(T));dim=list(ds);dim[a]-=1
        if len(T)>best.get(a,10**20):continue
        best[a]=len(T);tag=f'{"x".join(map(str,dim))}_m{len(T)}_C22_compressed-cut-{a}-{q}-{s}-{z}_Q.txt.gz';
        if not (BASE/tag).exists():write(BASE/tag,tuple(dim),T)
        H=dict(rank=len(T),path=tag,axes=[a,q,s],shape=dim,direct=b0,indirect=b1,pivots=p,variant=z);out.append(H);print('exact',H['path'],flush=True)
    f=BASE/f'C-FMM-28-compressed-cut-{path.name.split("_")[0]}-k{count}-v{variants}.json';f.write_text(json.dumps(dict(input=path.name,verified_arithmetic=out,scout=[list(z[:5])+[z[-1]] for z in top]),indent=2)+'\n')

if __name__=='__main__':run(Path(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]))
