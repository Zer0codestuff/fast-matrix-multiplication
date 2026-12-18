"""Finite modular scout for a global S_m-invariant pair kernel in merged E16."""
from collections import Counter,defaultdict,deque
from functools import lru_cache as memo
from itertools import product
import gzip,json,sys
from pathlib import Path
from time import perf_counter
from five_cut_transport import get_seed,cut_recipe
from merge_weighted_pairs_exact import load,read
from scout_one_vertex_pair_kernels import trace_labels,trace_post_e20
from six_cut_extra_scout import tag6
HERE=Path(__file__).resolve().parent
P=10000019


def reads(d,name,nmark):
    F=[(x,tag6(x,d,nmark)) for x,_ in (trace_post_e20(d) if '60246' in name else trace_labels(d,HERE/(name+'.json')))];Q=[];sel={};sizes=Counter(t for _,t in F)
    with gzip.open(HERE/(name+'.txt.gz'),'rt') as s:
        shape,n=load(s);assert n==len(F)
        for k,r in enumerate(s):
            X,T=F[k]
            if T in sel:continue
            sel[T]=k;_,r0=read(r);Q.append((T,r0,k,sizes[T]))
    return Q,shape


def coords(d,shape):
    S,_=get_seed();C=cut_recipe(d,S);R=[list(range(2*d)) for _ in range(3)]
    for r in C:
        a,i,_=r['cut'];R[a].pop(i)
    R[2].remove(2)
    assert tuple(map(len,R))==shape
    D=[]
    def c(v):
        a,u=divmod(v,d);return a,5 if u==d-1 else u if u<5 else u+1
    for k in range(3):D.append([(*c(a),*c(b)) for a,b in product(R[k],R[(k+1)%3])])
    return D


def one(j,Q,D,p,nmark):
    dt=perf_counter();r,s=(j+1)%3,(j+2)%3;A,B=D[r],D[s]
    @memo(480000)
    def row(x,y):
        a,u,b,v=A[x];c,w,e,h=B[y];z={}
        U,V,W,H=(t if t<6+nmark else z.setdefault(t,6+nmark+len(z)) for t in (u,v,w,h))
        return (a+2*U)+32*(b+2*V)+1024*(c+2*W)+32768*(e+2*H)
    G={};cols=[]
    for k,(T,F,raw,tdeg) in enumerate(Q):
        E=defaultdict(int);f=[(u,x%p) for u,x in F[r] if x%p];g=[(u,y%p) for u,y in F[s] if y%p]
        for x,a in f:
            for y,b in g:E[row(x,y)]+=a*b
        E={h:v%p for h,v in E.items() if v%p}
        for h,z in E.items():
            q=G.get(h)
            if q is None:G[h]=[1,k]
            else:q[0]+=1;q[1]^=k
        cols.append(E)
        if (k+1)%300==0:print(j,'columns',k+1,'rows',len(G),'seconds',round(perf_counter()-dt,2),flush=True)
    U=deque(h for h,z in G.items() if z[0]==1);alive=set(range(len(cols)))
    while U:
        k=U.popleft();n,i=G[k]
        if n!=1 or i not in alive:continue
        alive.remove(i)
        for h in cols[i]:
            a=G[h];a[0]-=1;a[1]^=i
            if a[0]==1:U.append(h)
    if not alive:return dict(factor=j,columns=len(cols),rows=len(G),core=0,nullity=0,candidates=[])
    H=defaultdict(dict);order=sorted(alive);ren={i:k for k,i in enumerate(order)}
    for i in order:
        for h,v in cols[i].items():H[h][ren[i]]=v
    C={}
    for z in sorted(H.values(),key=len):
        v=z.copy()
        while v:
            a=min(v);t=v[a];b=C.get(a)
            if b is None:
                w=pow(t,-1,p);C[a]={j:w*h%p for j,h in v.items()};break
            for u,h in b.items():
                m=(v.get(u,0)-t*h)%p
                if m:v[u]=m
                else:v.pop(u,None)
        if len(C)==len(order):break
    free=set(range(len(order)))-set(C);J=[]
    for u in sorted(free)[:64]:
        W={u:1}
        for i,b in sorted(C.items(),reverse=True):
            v=-sum(h*W.get(j,0) for j,h in b.items() if j!=i)%p
            if v:W[i]=v
        J.append(dict(pivot=Q[order[u]][0],tags=[[Q[order[r]][0],v,Q[order[r]][2],Q[order[r]][3]] for r,v in sorted(W.items())]))
    return dict(factor=j,columns=len(cols),rows=len(G),core=len(alive),nullity=len(free),candidates=J)


def run(d,name,p,nmark,vps):
    Q,S=reads(d,name,nmark);D=coords(d,S);print('start',d,S,len(Q),p,'marked',nmark,flush=True);B=[]
    for j in vps:
        R=one(j,Q,D,p,nmark);B.append(R)
        print('result',R['factor'],R['rows'],R['core'],R['nullity'],flush=True)
        (HERE/f'marked{nmark}-orbit-pair-kernel-d{d}-{p}-f{"".join(map(str,vps))}{"-E20" if "60246" in name else ""}.json').write_text(json.dumps(B,indent=2))

if __name__=='__main__':
    nmark=int(sys.argv[1]) if len(sys.argv)>1 else 2
    fps=tuple(map(int,sys.argv[2])) if len(sys.argv)>2 else (1,)
    run(27,sys.argv[3] if len(sys.argv)>3 else '49x54x53_m60290_Q_pairmerged',P,nmark,fps)
