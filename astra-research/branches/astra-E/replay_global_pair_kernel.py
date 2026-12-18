"""Lift verified invariant orbit relations and stream their exact pivot eliminations."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from functools import lru_cache as memo
from itertools import product
import gzip,json,sys
from math import lcm
from pathlib import Path
from orbit_dependency_transport import as_tuple,recon,active_order
from merge_weighted_pairs_exact import load,read,write,normalize
from scout_one_vertex_pair_kernels import trace_labels
from scout_global_orbit_pair_kernel import reads,coords
from five_cut_transport import get_seed,cut_recipe
HERE=Path(__file__).resolve().parent


def mapping(name,p):
    z=json.load(open(HERE/f'global-orbit-pair-kernel-d27-{p}.json'))
    q=next(c for c in z if c['factor']==1)
    return {as_tuple(r['pivot']):{as_tuple(k):v for k,v,_,_ in r['tags']} for r in q['candidates']}


def reconstruct(name,O=None,C=None,d=None):
    pp=[p for p in (10000019,10000079,10000103,10000121) if (HERE/f'global-orbit-pair-kernel-d27-{p}.json').exists()]
    maps=[mapping(name,p) for p in pp];assert len(maps)>=2 and all(set(x)==set(maps[0]) for x in maps)
    results=[];packet=HERE/'global-d27-fixed-C17-solution.json'
    fixed=json.load(open(packet)) if packet.exists() else None
    for t,P in maps[0].items():
        if fixed and t==as_tuple(fixed['pivot']):
            results.append((t,{as_tuple(k):F(v) for k,v in fixed['relation']}));continue
        if any(s.startswith('v') for s in t[1]):continue
        A={};fail=[]
        for k in set().union(*(set(d[t]) for d in maps)):
            y=0;U=1
            for p,d in zip(pp,maps,strict=True):
                b=d[t].get(k,0);y+=U*((b-y)*pow(U,-1,p)%p);U*=p
            x=recon(y,U)
            if x is None:fail.append(k);continue
            if x:A[k]=x
        if len(fail)==1 and O is not None:
            missing=fail.pop();known,D0=pair_residual(1,A,O,C);unknown,D1=pair_residual(1,{missing:F(1)},O,C);assert D1==1
            k=next(k for k,v in unknown.items() if v);A[missing]=F(-known.get(k,0),D0*unknown[k]);print('exact solve missing scalar',str(A[missing]),flush=True)
        if fail:
            print('rational lift needs more primes',t,len(fail),'of',len(P),flush=True);continue
        assert A[t]==1
        results.append((t,A))
    return results


def pair_residual(j,relation,O,coords,cutoff=6):
    r,s=(j+1)%3,(j+2)%3;A,B=coords[r],coords[s];den=lcm(*(q.denominator for q in relation.values()))
    @memo(480000)
    def row(x,y):
        a,u,b,v=A[x];c,w,e,h=B[y];z={}
        U,V,W,H=(t if t<cutoff else z.setdefault(t,cutoff+len(z)) for t in (u,v,w,h))
        return (a+2*U)+32*(b+2*V)+1024*(c+2*W)+32768*(e+2*H)
    S=defaultdict(int)
    for k,q in relation.items():
        col=O[k][0];z=int(q*den)
        for x,a in col[r]:
            for y,b in col[s]:S[row(x,y)]+=a*b*z
    return S,den

def exact_residual(j,relation,O,coords,d,cutoff=6):
    S,den=pair_residual(j,relation,O,coords,cutoff)
    bad=[(k,v) for k,v in S.items() if v]
    if bad:print('residual wrong',len(bad),bad[:4],flush=True);return False
    print('exact zero rows',len(S),'support',len(relation),flush=True);return True


def remaining(d):
    S,_=get_seed();C=cut_recipe(d,S);R=[list(range(2*d)) for _ in range(3)]
    for r in C:
        a,i,_=r['cut'];R[a].pop(i)
    R[2].remove(2);return R


def tile(d,u,v):
    a,b=active_order(u,d),active_order(v,d);P=dict(zip(a,b));act=set(range(5,d-1));P.update(zip(sorted(act-set(a)),sorted(act-set(b))))
    return {i+c*d:j+c*d for i,j in P.items() for c in range(2)}


def orientation(d,R,I,j,origin,target,A,B):
    if not any(w.startswith('v') for w in target[1][1]):return 1
    p=tile(d,origin,target[2]);ratio=1
    for k in ((j+1)%3,(j+2)%3):
        y=(k+1)%3;W={}
        for h,x in A[k]:
            a,b=divmod(h,len(R[y]));o,t=R[k][a],R[y][b];r=I[k][p.get(o,o)]*len(R[y])+I[y][p.get(t,t)];W[r]=x
        V=dict(B[k]);assert W.keys()==V.keys()
        u=next(iter(W));e=W[u]//V[u];assert e in (-1,1) and all(W[u]==e*x for u,x in V.items());ratio*=e
    return ratio


def go(d,name):
    Q,S=reads(d,name);C=coords(d,S);O={T:(f,k,size) for T,f,k,size in Q};F0=trace_labels(d,HERE/(name+'.json'));Z=reconstruct(name,O,C,d)
    assert Z is not None, 'CRT too short';W=[]
    for pivot,A in Z:
        if exact_residual(1,A,O,C,d):W.append((pivot,{T:q/O[T][2] for T,q in A.items()}))
    assert W
    pivot_idx={O[t][1]:i for i,(t,_) in enumerate(W)};P={};R=remaining(d);I=[{r:j for j,r in enumerate(a)} for a in R];j=1
    with gzip.open(HERE/(name+'.txt.gz'),'rt') as f:
        shape,n=load(f)
        for i,L in enumerate(f):
            if i in pivot_idx:P[pivot_idx[i]]=read(L)
    for i,(t,A) in enumerate(W):assert all(A.get(q,0)==int(i==k) for k,(q,_) in enumerate(W))
    path=HERE/('x'.join(map(str,S))+f'_m{n-len(W)}_Q_global_pair_drop.txt.gz');n0=0
    with gzip.open(HERE/(name+'.txt.gz'),'rt') as f,open(path,'wb') as g,gzip.GzipFile(filename='',mode='wb',fileobj=g,mtime=0,compresslevel=5) as z:
        load(f);z.write((' '.join(map(str,['FMMQ1',*S,n-len(W)]))+'\n').encode())
        for i,L in enumerate(f):
            orig,t=F0[i];N=[(k,A[t]) for k,(p,A) in enumerate(W) if t in A]
            if not N:z.write(L.encode());n0+=1;continue
            if i in pivot_idx:continue
            f0,k,size=O[t];w,v=read(L);Q=dict((x,w*y) for x,y in v[j]);s=orientation(d,R,I,j,F0[k][0],(i,t,orig),f0,v)
            for h,q in N:
                wp,pv=P[h]
                for x,y in pv[j]:Q[x]=Q.get(x,0)-s*q*wp*y
            w2,vec=normalize(Q);assert w2
            v=list(v);v[j]=vec;write(z,w2,v);n0+=1
    assert n0==n-len(W)
    (HERE/(path.name.removesuffix('.txt.gz')+'.json')).write_text(json.dumps(dict(d=d,old_rank=n,rank=n0,pivots=[t for t,_ in W],
        relations=[[[k,str(q)] for k,q in sorted(A.items())] for _,A in W]),indent=2));print(path.name,flush=True)

if __name__=='__main__':go(int(sys.argv[1]) if len(sys.argv)>1 else 27,sys.argv[2] if len(sys.argv)>2 else '49x54x53_m60290_Q_pairmerged')
