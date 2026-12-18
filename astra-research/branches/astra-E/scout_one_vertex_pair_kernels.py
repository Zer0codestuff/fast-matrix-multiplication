"""Sparse modular search for another m-fold elimination supported on a single moving vertex."""
from collections import defaultdict,deque
import gzip,json,sys
from pathlib import Path
from five_cut_transport import labels,symbolic
from orbit_dependency_transport import as_tuple
from merge_weighted_pairs_exact import load,read
HERE=Path(__file__).resolve().parent
P=10000019


def trace_labels(d,merged):
    E=json.load(open(HERE/'five-cut-death-seed.json'));R=json.load(open(HERE/'six-cut-partial-scout-d9.json'));F=json.load(open(HERE/'five-cut-relations-m9.json'))
    M=json.load(open(HERE/'five-cut-symbolic-relations.json'))
    old={as_tuple(q[0]) for A in E['stages'] for q in A}|{as_tuple(q[0]) for q in R['results'][4]['death_seed']}
    for r in F['relations']:old.update(as_tuple(v) for v in r['drop_symbols'])
    old.update(('boundary',('f2',),(k,)) for k in (0,14,15,16,23))
    old.update((t[0],tuple('f'+str(v) for v in t[1]),(t[2],)) for s in M if 'merge' in s for t in (s['merge'][0],))
    B=[(t,symbolic(t,d)) for t in labels(d) if symbolic(t,d) not in old]
    for k in range(3):B.append((('C17',(),(k,)),('C17',(),(k,))))
    G=json.load(open(merged));assert len(B)==G['old_rank'];drop={i for p in G['groups'] for i in p[1:]};out=[t for i,t in enumerate(B) if i not in drop]
    assert len(out)==G['rank'];return out


def trace_post_e20(d):
    F=trace_labels(d,HERE/'49x54x53_m60290_Q_pairmerged.json');out=[]
    for raw,tag in F:
        if tag in (('C17',(),(1,)),('triangle',('X','f0','f2'),(3,))):continue
        if tag in (('boundary',('v0',),(8,)),('boundary',('v0',),(11,))):continue
        out.append((raw,tag))
    assert len(out)==60246
    return out


def swap_maps(d,vertex,fresh,shape):
    from five_cut_transport import get_seed,cut_recipe
    S,_=get_seed();C=cut_recipe(d,S);R=[list(range(2*d)) for _ in range(3)]
    for r in C:
        a,i,_=r['cut'];R[a].pop(i)
    R[2].remove(2)
    assert tuple(map(len,R))==shape
    U=[]
    def swap(x):
        c,v=divmod(x,d);return c*d+(fresh if v==vertex else vertex if v==fresh else v)
    for i,rr in enumerate(R):
        y=i+1 if i<2 else 0;D={v:k for k,v in enumerate(R[y])};B={v:k for k,v in enumerate(rr)}
        U.append([(B[swap(a)]*len(R[y])+D[swap(b)]) for a in rr for b in R[y]])
    return U


def one(p,j,F,vertex,include_fixed,transposition=0):
    factor=j
    Q=[];tags=[];source=[];target=set(range(vertex,vertex+max(1,transposition)))
    with gzip.open(p,'rt') as z:
        shape,n=load(z);assert n==len(F)
        for i,L in enumerate(z):
            T,tag=F[i];ordinary={v for v in T[1] if 5<=v<d-1};
            if ordinary==target or (not ordinary and include_fixed):
                _,r=read(L);Q.append(r);tags.append(tag);source.append(i)
    a,b=(j+1)%3,(j+2)%3;side=shape[b]*shape[(b+1)%3];G={};cols=[]
    U=[swap_maps(d,vertex+k,vertex+transposition+k,shape) for k in range(transposition)]
    for k,r in enumerate(Q):
        E=[];f=[(p,x%P) for p,x in r[a] if x%P];g=[(u,y%P) for u,y in r[b] if y%P]
        if U:
            D={p*side+u:x*y%P for p,x in f for u,y in g}
            for W in U:
                X,Y=W[a],W[b];D0=D.copy()
                for h,z in D0.items():
                    p,u=divmod(h,side);t=X[p]*side+Y[u]
                    D[t]=(D.get(t,0)-z)%P
                    if not D[t]:D.pop(t,None)
            E=list(D.items())
        else:
            E=[(p*side+u,x*y%P) for p,x in f for u,y in g]
        for h,z in E:
            q=G.get(h)
            if q is None:G[h]=[1,k]
            else:q[0]+=1;q[1]^=k
        cols.append(E)
    print(j,include_fixed,'columns',len(cols),'rows',len(G),flush=True)
    U=deque(h for h,z in G.items() if z[0]==1);alive=set(range(len(cols)))
    while U:
        k=U.popleft();n,i=G[k]
        if n!=1 or i not in alive:continue
        alive.remove(i)
        for h,_ in cols[i]:
            a=G[h];a[0]-=1;a[1]^=i
            if a[0]==1:U.append(h)
    print(j,include_fixed,'after peeling',len(alive),flush=True)
    if not alive:return dict(factor=factor,include_fixed=include_fixed,columns=len(cols),pair_rows=len(G),core=0,nullity=0)
    H=defaultdict(dict)
    order=sorted(alive,key=lambda i:(any(t.startswith('v') for t in tags[i][1]),i));ren={i:k for k,i in enumerate(order)}
    for i in order:
        for h,v in cols[i]:H[h][ren[i]]=v
    C={}
    for z in sorted(H.values(),key=len):
        v=z.copy()
        while v:
            a=min(v);t=v[a];b=C.get(a)
            if b is None:
                w=pow(t,-1,P);C[a]={j:w*h%P for j,h in v.items()};break
            for j,h in b.items():
                m=(v.get(j,0)-t*h)%P
                if m:v[j]=m
                else:v.pop(j,None)
        if len(C)==len(order):break
    free=set(range(len(order)))-set(C);moving=[i for i in free if any(t.startswith('v') for t in tags[order[i]][1])]
    R=[]
    for u in moving[:8]:
        W={u:1}
        for i,b in sorted(C.items(),reverse=True):
            v=-sum(h*W.get(j,0) for j,h in b.items() if j!=i)%P
            if v:W[i]=v
        R.append(dict(pivot_original_position=source[order[u]],pivot_tag=tags[order[u]],terms=[[source[order[j]],v,tags[order[j]]] for j,v in sorted(W.items())]))
    print(factor,include_fixed,'nullity',len(free),'moving pivots',len(moving),flush=True)
    return dict(factor=factor,include_fixed=include_fixed,columns=len(cols),pair_rows=len(G),core=len(alive),nullity=len(free),moving=len(moving),candidates=R)

if __name__=='__main__':
 d=int(sys.argv[1]) if len(sys.argv)>1 else 27;f=sys.argv[2] if len(sys.argv)>2 else '49x54x53_m60290_Q_pairmerged'
 tags=trace_labels(d,HERE/(f+'.json'));B=[]
 delta=int(sys.argv[3]) if len(sys.argv)>3 and sys.argv[3]!='delta' else int('delta' in sys.argv[3:])
 for plus in ((False,) if delta else (False,True)):
    for j in range(3):
        B.append(one(HERE/(f+'.txt.gz'),j,tags,5,plus,transposition=delta));(HERE/f'one-vertex-pair-kernel-scout-d{d}{("-delta" if delta==1 else f"-delta{delta}") if delta else ""}.json').write_text(json.dumps(B,indent=2))
