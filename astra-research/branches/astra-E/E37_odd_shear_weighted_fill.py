"""Optimise the C column after an exact B-side shear restriction; preserve all old zeros."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from random import Random
from time import perf_counter
from pathlib import Path
import gzip,sys,json
from merge_weighted_pairs_exact import load,read,norm,normalize
from solve_B1_quadratic_orbit_completion import System
from scout_E28_with_B_oblique_crop import apply

def data(path,ax,a,b):
 tags=json.load(open(str(path).removesuffix('.txt.gz')+'-tags.json'));T=[]
 with gzip.open(path,'rt') as f:
    h=load(f);S=[int(v) for v in h[0]];T=[read(L) for L in f]
 N=S[ax];d=N//2;x=d+a;y=d+b;assert x!=y and x<N and y<N;left=(ax-1)%3;rt=(ax+1)%3;G=defaultdict(list);O=[];NA=0
 for (w,V),tag in zip(T,tags,strict=True):
    A=V[ax];R=V[left]
    if all(i//S[rt] in (x,y) for i,c in A) and [(i%S[rt],c) for i,c in A if i//S[rt]==x]==[(i%S[rt],-c) for i,c in A if i//S[rt]==y]:NA+=1;continue
    H=defaultdict(int);D={}
    for i,c in R:
        j,l=divmod(i,N)
        if l==x:H[j]+=c
        if l==y:H[j]-=c;continue
        D[j*(N-1)+l-int(l>y)]=-c
    H={j:c for j,c in H.items() if c}
    if not H:
        if not D:O.append(tag)
        continue
    q=H[min(H)];k=(tuple(sorted((i,F(c,q)) for i,c in H.items())),tuple(sorted((i,F(c,q)) for i,c in D.items())));G[k].append(tag)
 return S,len(T),G,O,NA

def run(path,ax,a,b,tries):
 t0=perf_counter();S,n,G,O,NA=data(path,ax,a,b);r=Random(46472);K=list(G);C=[(dict(u),dict(v),len(G[k])) for u,v in K for k in [(u,v)]];M=[i for i,(u,v,w) in enumerate(C) if not v];M0=[i for i in range(len(C)) if i not in set(M)];allids=range(len(K));N=S[(ax-1)%3];base=System()
 for i in M:u,v,w=C[i];base.add(u,v,i)
 root=len(base.R);print('dimension',S,'groups',len(K),'Adead',NA,'C-fixed',len(O),'C-protect',len(M),'rank protected',root,'weights',dict(Counter(w for u,v,w in C)),flush=True)
 typ=[sorted(M0,key=lambda i:(-C[i][2],len(C[i][0]),i)),sorted(M0,key=lambda i:(len(C[i][0]),-C[i][2],i)),sorted(M0,key=lambda i:(-len(C[i][0]),-C[i][2],i)),list(reversed(M0))];best=0;H0=[]
 for t in range(tries):
    if t<len(typ):ids=typ[t]
    else:
        ids=list(M0);r.shuffle(ids)
        if t%2:ids.sort(key=lambda i:-C[i][2])
    P=System()
    for i in M:
        u,v,w=C[i];P.add(u,v,i)
    Q=[]
    for i in ids:
        u,v,w=C[i];z,_=P.add(u,v,i)
        if z>0:Q.append(i)
        if len(P.R)==N:break
    H=P.solution(N);z=0;D=[]
    for i,(a0,b0,w) in enumerate(C):
        E=dict(b0)
        for g,c in a0.items():apply(H[g],-c,E)
        if not E:z+=w;D.extend(G[K[i]])
    if z>best:
        best=z;H0.append(dict(trial=t,products=n-z-len(O)-NA,additional_drops=z-sum(C[i][2] for i in M),zero_groups=D,chosen=[G[K[i]][0] for i in Q],fill=[[(j,str(c)) for j,c in sorted(V.items())] for V in H]));print('best',H0[-1]['products'],'new',H0[-1]['additional_drops'],'Czero',z,'trial',t,'sec',round(perf_counter()-t0,1),flush=True)
        Path(str(path).removesuffix('.txt.gz')+f'-E37-shear-fill-{ax}-{a}-{b}.json').write_text(json.dumps(dict(source=str(path),line_rank=len(P.R),protected_rank=root,records=H0),indent=2)+'\n')
if __name__=='__main__':run(Path(sys.argv[1]),*map(int,sys.argv[2:6]))
