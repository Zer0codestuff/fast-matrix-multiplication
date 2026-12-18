"""Find sixth oblique cuts by orbit-constrained pivot group selection."""
from collections import Counter,defaultdict
from itertools import combinations
import json,sys
from pathlib import Path
import numpy as np
from five_cut_transport import get_seed,labels,symbolic,construct_prefix,cut_recipe,construct
HERE=Path(__file__).resolve().parent
P=10000019


def tag6(L,d,extra):
    z,V,r=L
    def keyword(U):
        keep={}
        return tuple('X' if v==d else 'L' if v==d-1 else 'f'+str(v) if v<5+extra else
                     'v'+str(keep.setdefault(v,len(keep))) for v in U)
    Q=min(keyword(V[k:]+V[:k]) for k in range(3)) if z=='triangle_cube' else keyword(V)
    return z,Q,r


def insert(row,B):
    z=row.copy()
    while True:
        q=np.flatnonzero(z)
        if not len(q):return False
        j=int(q[0]);v=int(z[j])
        if j not in B:B[j]=z*pow(v,-1,P)%P;return True
        z=(z-v*B[j])%P


def split(w,A,axis,coord,mode):
    x,y=(axis-1)%3,axis
    if mode=='col':x,y=y,x
    X,Y=w.factors[x],w.factors[y]
    if mode=='col':X,Y=X.transpose(0,2,1),Y.transpose(0,2,1)
    W=X[:,:,np.arange(X.shape[2])!=coord];direct=np.any(W,axis=(1,2))
    raw=Y[:,coord,:];good=raw.any(axis=1)
    # Reward the ability of one row to annihilate already proportional forms.
    mag=np.gcd.reduce(raw,axis=1);nz=mag!=0
    can=np.zeros_like(raw);can[nz]=raw[nz]//mag[nz,None]
    atom=np.argmax(can!=0,axis=1);can*=np.where(can[np.arange(len(can)),atom]<0,-1,1)[:,None]
    hashes=[bytes(z) if ok else b'' for z,ok in zip(can,good)];count=Counter(k for k,a in zip(hashes,direct) if a)
    strength=np.array([count[k] if k else 0 for k in hashes]);nz=np.count_nonzero(Y,axis=(1,2))
    return raw,direct,good,strength,nz


def inverse_prime(A,p=P):
    n=len(A);W=np.column_stack((A,np.eye(n,dtype=np.int64)))%p
    for k in range(n):
        i=k+int(np.flatnonzero(W[k:,k])[0]);W[[i,k]]=W[[k,i]]
        W[k]=W[k]*pow(int(W[k,k]),-1,p)%p
        v=W[:,k].copy();v[k]=0;W=(W-v[:,None]*W[k])%p
    return W[:,n:]


def mod_cut_rank(w,axis,coord,mode,B,vs,alive,p=P):
    y=axis if mode=='row' else (axis-1)%3;Y=w.factors[y]
    if mode=='col':Y=Y.transpose(0,2,1)
    Z=Y.reshape(w.rank,-1)%p;B=B%p
    I=inverse_prime(B[vs],p);E=(I@Z[vs])%p;D=(Z-B@E)%p
    g=alive&np.any(D!=0,axis=1)
    return int(g.sum()),(int((~alive).sum()),int((alive&(~g)).sum()))


def trial(w,T,groups,d,axis,c,mode,R,PASSES,extra):
    B,alive,good,C,nn=split(w,T,axis,c,mode);M=d-6-extra;length=B.shape[1];mfix=length-2*M;B=B%P
    one=[[i for i in v if good[i]][:M] for tag,v in groups.items() if len(v)==M and sum(x[:1]=='v' for x in tag[1])==1]
    one=[v for v in one if len(v)==M];fixed=[v[0] for tag,v in groups.items() if len(v)==1 and not any(x[:1]=='v' for x in tag[1]) and good[v[0]]]
    if len(one)<2 or len(fixed)<mfix:return
    order=lambda i:(-(100*int(alive[i])+int(C[i])),int(nn[i]),i)
    one.sort(key=lambda v:order(v[0]));fixed.sort(key=order)
    best=None;ok=0
    for p,q in combinations(one[:32],2):
        Z={};vs=p+q
        if not all(insert(B[i],Z) for i in vs):continue
        vs=vs.copy()
        for i in fixed:
            if insert(B[i],Z):vs.append(i)
            if len(vs)==length:break
        if len(vs)!=length:continue
        ok+=1;pivots=list(map(int,w.ids[vs]));rank,kill=mod_cut_rank(w,axis,c,mode,B,vs,alive)
        score=(rank,pivots)
        if best is None or score<best[0]:
            shape=list(w.shape);shape[axis]-=1
            info=dict(rank=rank,cut=[axis,c,mode],original=R[axis][c],shape=shape,death=list(kill),
                      pivot_tags=sorted(set(T[i] for i in vs)),pivots=pivots,baseline_direct=int((~alive).sum()))
            best=(score,info)
        if ok>=PASSES:break
    if best:return best[1]


def run(d,passes=2,extra=1):
    S,_=get_seed();C=cut_recipe(d,S);w=construct_prefix(d,C);L=labels(d);T=[tag6(L[i],d,extra) for i in map(int,w.ids)]
    G=defaultdict(list)
    for i,t in enumerate(T):G[t].append(i)
    R=[list(range(2*d)) for _ in range(3)]
    for k in C:
        a,b,_=k['cut'];R[a].pop(b)
    out=[]
    print('start',d,w.shape,w.rank,flush=True)
    for a in range(3):
        for c,i in enumerate(R[a]):
            if 5+extra<=i%d<d-1:continue
            for mode in ('row','col'):
                res=trial(w,T,G,d,a,c,mode,R,passes,extra)
                if res:
                    print('option',res['cut'],'original',res['original'],'shape',res['shape'],'rank',res['rank'],'kills',res['death'],flush=True)
                    out.append(res)
        out.sort(key=lambda x:x['rank']);(HERE/f'six-cut-scout-extra{extra}-d{d}.json').write_text(json.dumps(dict(d=d,extra=extra,base=w.rank,results=out),indent=2))
    return out

if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 9,int(sys.argv[2]) if len(sys.argv)>2 else 2,int(sys.argv[3]) if len(sys.argv)>3 else 1)
