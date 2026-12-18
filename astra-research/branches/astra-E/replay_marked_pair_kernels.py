"""Exact finite m-fold transfer of two marked-vertex pair relations."""
from fractions import Fraction as F
import gzip,json,sys
from pathlib import Path
from orbit_dependency_transport import as_tuple,recon
from merge_weighted_pairs_exact import load,read,write,normalize
import scout_marked_orbit_pair_kernel as M
import scout_global_orbit_pair_kernel as G
from scout_one_vertex_pair_kernels import trace_labels
from six_cut_extra_scout import tag6
from replay_global_pair_kernel import exact_residual,reconstruct,remaining,orientation
HERE=Path(__file__).resolve().parent


def marked_lift():
    pp=[p for p in (10000019,10000079,10000103,10000121) if (HERE/f'marked-orbit-pair-kernel-d27-{p}.json').exists()];Ds=[]
    for p in pp:
        q=next(c for c in json.load(open(HERE/f'marked-orbit-pair-kernel-d27-{p}.json')) if c['factor']==1)
        Ds.append({as_tuple(r['pivot']):{as_tuple(k):v for k,v,_,_, in r['tags']} for r in q['candidates']})
    assert len(Ds)>=2 and all(set(o)==set(Ds[0]) for o in Ds)
    R=[]
    for t in (('boundary',('f5',),(8,)),('boundary',('f5',),(11,))):
        A={};errors=0
        for k in set().union(*(set(d[t]) for d in Ds)):
            y=0;U=1
            for p,d in zip(pp,Ds,strict=True):
                b=d[t].get(k,0);y+=U*((b-y)*pow(U,-1,p)%p);U*=p
            x=recon(y,U)
            if x is None:errors+=1;continue
            if x:A[k]=x
        if errors:print('insufficient CRT',t,errors,flush=True);continue
        assert A[t]==1 and all('f5' in k[1] for k in A)
        R.append((t,A))
    return R


def mark(T,d,x):
    z,U,r=T
    return tag6((z,tuple(5 if i==x else x if i==5 else i for i in U),r),d,1)


def mark_order(T,d,anchor):
    z,U,r=T
    def rec(V):
        D={};Q=[]
        for v in V:
            a='f5' if v==anchor else 'f'+str(v) if v<5 else 'L' if v==d-1 else 'X' if v==d else 'v'+str(D.setdefault(v,len(D)))
            Q.append(a)
        return tuple(Q),list(D)
    return min(rec(U[k:]+U[:k]) for k in range(3))[1] if z=='triangle_cube' else rec(U)[1]


def sign(d,R,I,j,A,B,U,V,anchor):
    a,b=mark_order(U,d,5),mark_order(V,d,anchor);P=dict(zip([5,*a],[anchor,*b]));V0=set(range(5,d-1))
    P.update(zip(sorted(V0-set(P)),sorted(V0-set(P.values()))));P={u+k*d:v+k*d for u,v in P.items() for k in (0,1)}
    e=1
    for k in ((j+1)%3,(j+2)%3):
        l=(k+1)%3;W={}
        for h,x in A[k]:
            q,p=divmod(h,len(R[l]));g,t=R[k][q],R[l][p];r=I[k][P.get(g,g)]*len(R[l])+I[l][P.get(t,t)];W[r]=x
        C=dict(B[k]);assert W.keys()==C.keys(),(U,V,anchor)
        u=next(iter(W));f=W[u]//C[u];assert f in (-1,1) and all(W[u]==f*x for u,x in C.items());e*=f
    return e


def go(d,name):
    F0=trace_labels(d,HERE/(name+'.json'));Q,S=M.reads(d,name);D=M.coords(d,S);R=remaining(d);I=[{r:j for j,r in enumerate(a)} for a in R];j=1
    O={T:(f,k,size) for T,f,k,size in Q};Z=marked_lift();W=[]
    for pivot,A in Z:
        if exact_residual(j,A,O,D,d,cutoff=7):W.append((pivot,{T:q/O[T][2] for T,q in A.items()}))
    assert W
    H,Gshape=G.reads(d,name);T0={T:(f,k,size) for T,f,k,size in H};GD=G.coords(d,Gshape);W0=[]
    for pivot,A in reconstruct(name,T0,GD,d):
        if exact_residual(j,A,T0,GD,d):W0.append((pivot,{T:q/T0[T][2] for T,q in A.items()}))
    lookup={t:k for k,(t,_) in enumerate(W)};idx={};P={}
    for k,(orig,t) in enumerate(F0):
        if orig[0]=='boundary' and len(orig[1])==1 and 5<=orig[1][0]<d-1:
            a=orig[1][0];q=mark(orig,d,a)
            if q in lookup:idx[k]=(lookup[q],a)
    baseidx={T0[t][1]:k for k,(t,_) in enumerate(W0)}
    assert len(idx)==len(W)*(d-6)
    assert not (set(idx)&set(baseidx))
    with gzip.open(HERE/(name+'.txt.gz'),'rt') as f:
        shape,n=load(f)
        for i,L in enumerate(f):
            if i in idx:P[idx[i]]=read(L)
            if i in baseidx:P[(baseidx[i],-1)]=read(L)
    for k,(t,A) in enumerate(W):assert all(A.get(q,0)==int(k==j) for j,(q,_) in enumerate(W))
    for k,(t,A) in enumerate(W0):assert all(A.get(q,0)==int(k==j) for j,(q,_) in enumerate(W0))
    assert all(('boundary',('v0',),t[2]) not in A for t,_ in W for _,A in W0)
    size=n-len(idx)-len(baseidx);path=HERE/('x'.join(map(str,S))+f'_m{size}_Q_global_marked_drop.txt.gz');n0=0
    with gzip.open(HERE/(name+'.txt.gz'),'rt') as f,open(path,'wb') as g,gzip.GzipFile(filename='',mode='wb',fileobj=g,mtime=0,compresslevel=5) as z:
        load(f);z.write((' '.join(map(str,['FMMQ1',*S,size]))+'\n').encode())
        for i,L in enumerate(f):
            if i in idx or i in baseidx:continue
            raw,t=F0[i];N=[]
            for k,(t0,A) in enumerate(W0):
                if t in A:N.append(((k,-1),A[t],t))
            for a in set(u for u in raw[1] if 5<=u<d-1):
                q=mark(raw,d,a)
                for k,(_,A) in enumerate(W):
                    if q in A:N.append(((k,a),A[q],q))
            if not N:z.write(L.encode());n0+=1;continue
            w,v=read(L);K0=dict((x,w*y) for x,y in v[j]);sigs={}
            for (p,a),c,q in N:
                wp,pv=P[p,a]
                if a not in sigs:
                    if a==-1:
                        f0,k,_=T0[t];sigs[a]=orientation(d,R,I,j,F0[k][0],(i,t,raw),f0,v)
                    else:
                        f0,k,_=O[q];sigs[a]=sign(d,R,I,j,f0,v,F0[k][0],raw,a)
                for x,y in pv[j]:K0[x]=K0.get(x,0)-sigs[a]*c*wp*y
            w2,vec=normalize(K0);assert w2
            v=list(v);v[j]=vec;write(z,w2,v);n0+=1
    assert n0==size
    (HERE/(path.name.removesuffix('.txt.gz')+'.json')).write_text(json.dumps(dict(d=d,old_rank=n,rank=n0,
        fixed_eliminations=len(baseidx),marked_eliminations=len(idx),marked_supports=[len(A) for _,A in W],fixed_supports=[len(A) for _,A in W0],
        marked_relations=[[[k,str(q)] for k,q in sorted(A.items())] for _,A in W],fixed_relations=[[[k,str(q)] for k,q in sorted(A.items())] for _,A in W0]),indent=2));print(path.name,flush=True)

if __name__=='__main__':go(int(sys.argv[1]) if len(sys.argv)>1 else 27,sys.argv[2] if len(sys.argv)>2 else '49x54x53_m60290_Q_pairmerged')
