"""Find exact singleton zeroes and proportional factor-pair merges with a tail corner missing."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict, Counter
from itertools import product,combinations
from random import Random
from functools import cache
import sys,json,time,gzip,hashlib
from install_E51_column_aggregate import load,read,norm,normalize
HERE=Path(__file__).resolve().parent
P=(1000000007,1000000009)

def index_terms(V,N,seed,active=True):
    invs=[];R=Random(seed);T=[tuple(R.randrange(p)for _ in range(N))for p in P];hash={};indexes=[[]for _ in range(N)];H0={}
    @cache
    def inv(q):return tuple(pow(q,-1,p)for p in P)
    @cache
    def pruned(v,h):
        X=tuple((i,c)for i,c in v if i!=h)
        return norm(X)[0] if X else ()
    exact_class={};first=defaultdict(list);ids=[];sparse=[]
    for j,v in enumerate(V):
        X,_=norm(v);u=X[0][1]
        k=exact_class.setdefault(X,len(exact_class));ids.append(k);first[k].append(j)
        s=tuple(sum(r[i]*a for i,a in X)%p for r,p in zip(T,P));val=tuple(z*q%p for z,q,p in zip(s,inv(u),P));H0.setdefault(val,[]).append(j);sparse.append(X)
        for i,a in X:indexes[i].append((j,a,s))
    if not active:return ids,first,{},{}
    singles={i:{j for j,a,s in J if len(sparse[j])==1}for i,J in enumerate(indexes)}
    M=defaultdict(set)
    for h,J in enumerate(indexes):
        H=defaultdict(list)
        for j,a,s in J:
            v=sparse[j];m=len(v)
            if m==1:continue
            u=v[1][1] if h==v[0][0] else v[0][1]
            key=tuple((z-a*r[h])*q%p for z,q,r,p in zip(s,inv(u),T,P))
            X=None
            for k in H.get(key,()):
                if ids[j]==ids[k]:continue
                if X is None:X=pruned(v,h)
                if X==pruned(sparse[k],h):M[tuple(sorted((j,k)))].add(h)
            for k in H0.get(key,()):
                if ids[j]==ids[k] or any(h==q for q,w in sparse[k]):continue
                if X is None:X=pruned(v,h)
                if X==sparse[k]:M[tuple(sorted((j,k)))].add(h)
            H[key].append(j)
    return ids,first,singles,M

def run(name,mask,arch=False):
    tick=time.monotonic();path=Path(name)
    with gzip.open(path,'rt')as f:S,r=load(f);U=tuple(read(l)for l in f)
    shapes=tuple(S[p]*S[(p+1)%3]for p in range(3));F0=tuple(tuple(V[p]for w,V in U)for p in range(3))
    D=[index_terms(F0[q],shapes[q],319000+q,q in mask)for q in range(3)]
    gids,byclass,singles,near=zip(*D,strict=True)
    stats=[]
    for p in range(3):
        q=dict(leg=p,singletons=sum(map(len,singles[p].values())),near_pairs=len(near[p]),hash_exact_classes=len(byclass[p]),full_common_multigroup=sum(len(v)>1 for v in byclass[p].values()));stats.append(q);print(q,flush=True)
    score=defaultdict(Counter)
    def matching(p,c,xyz):
        a,b=divmod(c,S[(p+1)%3]);I=xyz[p];J=xyz[(p+1)%3]
        if (I is not None and I!=a) or (J is not None and J!=b):return None
        W=list(xyz);W[p],W[(p+1)%3]=a,b;return W
    def emit(p,c,q,d,w):
        T=matching(p,c,[None]*3)
        if q is not None:
            T=matching(q,d,T)
            if T is None:return
        for xyz in product(*(range(S[i])if v is None else [v]for i,v in enumerate(T))):score[xyz][w]+=1
    for p in mask:
        for i,group in singles[p].items():
            for j in group:emit(p,i,None,None,('zero',j))
        for a,b in near[p]:
            for q in range(3):
                if q==p:continue
                if gids[q][a]==gids[q][b]:
                    for i in near[p][a,b]:emit(p,i,None,None,('pair',a,b))
                elif q in mask and q>p and (a,b)in near[q]:
                    for i in near[p][a,b]:
                        for j in near[q][a,b]:emit(p,i,q,j,('pair',a,b))
    # A cheap upper score (some different pairs are the same merge component);
    # every logged verified score subsequently replays all sparse linear forms.
    def cheap(xy0):
        xyz,D=xy0;gone={t[1] for t in D if t[0]=='zero'};edges=[t[1:]for t in D if t[0]=='pair'and not (set(t[1:])&gone)];H={}
        def rt(i):
            while i in H:i=H[i]
            return i
        for a,b in edges:
            x,y=rt(a),rt(b)
            if x!=y:H[x]=y
        return len(gone)+len(H),xyz
    priorities=sorted((cheap(x)for x in score.items()),key=lambda z:(-z[0],z[1]))
    def materialize(xyz,cycles):
        coords=tuple(xyz[i]*S[(i+1)%3]+xyz[(i+1)%3]if i in mask else -1 for i in range(3));Q=[]
        for w,V in U:
            F1=tuple(tuple((i,c)for i,c in v if i!=q)for v,q in zip(V,coords,strict=True))
            if all(F1):Q.append((w,F1))
        q0=len(Q)
        rounds=[]
        for round in range(cycles):
            count=0
            for p in range(3):
                a,b=(p+1)%3,(p+2)%3;G=defaultdict(list)
                for i,(w,V)in enumerate(Q):
                    u,c=norm(V[a]);v,d=norm(V[b]);G[u,v].append((w*c*d,V[p]))
                W=[]
                for (u,v),L in G.items():
                    if len(L)==1:
                        c,S0=L[0];R=[None]*3;R[p],R[a],R[b]=S0,u,v;W.append((c,tuple(R)));continue
                    X=defaultdict(F)
                    for w,Z in L:
                        for k,c in Z:X[k]+=w*c
                    c,S0=normalize(X)
                    if c:
                        R=[None]*3;R[p],R[a],R[b]=tuple(S0),u,v;W.append((c,tuple(R)))
                count+=len(Q)-len(W);Q=W
            rounds.append(count)
            if not count:break
        return Q,q0,rounds
    best=[];great=None
    limit=int(next((x.split('=',1)[1]for x in sys.argv if x.startswith('--limit=')),'12'))
    if hit:=next((x.split('=',1)[1]for x in sys.argv if x.startswith('--tail=')),None):priorities=[(0,tuple(map(int,hit.split(','))))]
    for _,xyz in priorities[:min(limit,len(priorities))]:
        Q,q0,rounds=materialize(xyz,3);item=dict(tail=xyz,rank=len(Q),direct_rank=q0,deleted=r-len(Q),iterative_merges=rounds);best.append(item);print(item,flush=True)
        if great is None or len(Q)<len(great[0]):great=(Q,item)
    result=dict(source=path.name,shape=S,original=r,leg_hole_mask=mask,index_stats=stats,distinct_cheaps=len(priorities),top_cheap=priorities[:24],materialized=best,secs=time.monotonic()-tick,scope='one arbitrary common role coordinate per axis; chosen holes omit one coefficient in each masked phase; hash pair candidates audit in exact integers; first few seed triples receive full exact projected pair remerge')
    if arch and great:
        Q,item=great;a,b,c=S
        name=path.name.removesuffix('.txt.gz')+f'-corner{"".join(map(str,mask))}-rank{len(Q)}.txt.gz'
        h=hashlib.sha256()
        with open(HERE/name,'wb')as phys,gzip.GzipFile(filename='',fileobj=phys,mode='wb',mtime=0)as f:
            def put(v):h.update(v);f.write(v)
            put(f'FMMQ1 {a} {b} {c} {len(Q)}\n'.encode())
            for w,Z in Q:
                v=[w.numerator,w.denominator]
                for X in Z:v.extend((len(X),*(i for y in X for i in y)))
                put((' '.join(map(str,v))+'\n').encode())
        result.update(archive=name,sha256_uncompressed=h.hexdigest(),chosen=item)
    J=HERE/(path.name.removesuffix('.txt.gz')+f'-corner-scout{"".join(map(str,mask))}.json');J.write_text(json.dumps(result,indent=2)+'\n');print({k:v for k,v in result.items()if k not in ('materialized','top_cheap')},flush=True)
if __name__=='__main__':run(sys.argv[1],tuple(map(int,sys.argv[2])),'--archive' in sys.argv)
