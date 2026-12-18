"""Find genuine 3→2 rational checks with exactly one repeated direction."""
from collections import defaultdict, Counter
from itertools import combinations
from pathlib import Path
import sys,json
import numpy as np
from lita_pencil3 import pencil
from lita_exact_block_rank import read,write,BASE,OLD
p=65521

def project(D,ax,rng):
    n=max(max(z[1+ax][::2]) for z in D)+1
    U=rng.integers(0,p,(n,3),dtype=np.int64)
    Z=np.zeros((len(D),3),dtype=np.int64)
    for i,r in enumerate(D):
        a=r[1+ax];u=np.array([v%p for v in a[1::2]],dtype=np.int64)
        Z[i]=u@U[list(a[::2])]%p
    return Z

def run(f):
    rng=np.random.default_rng(550178)
    dims,D=read(f);P=[project(D,ax,rng) for ax in range(3)]
    dead=set();new=[];ct=Counter();S=[]
    for ax in range(3):
        b,c=(ax+1)%3,(ax+2)%3;G=defaultdict(list)
        for i,row in enumerate(D):G[row[1+ax]].append(i)
        for j in G.values():
            if len(j)<2:continue
            jset=set(j);ct['duplicated_classes']+=1
            for u,v in combinations(j,2):
                if u in dead or v in dead:continue
                if D[u][1+b]==D[v][1+b] or D[u][1+c]==D[v][1+c]:continue
                X=np.cross(P[b][u],P[b][v])%p;Y=np.cross(P[c][u],P[c][v])%p
                if not X.any() or not Y.any():continue
                ct['distinct_pairs']+=1
                ok=np.flatnonzero((P[b]@X%p==0)&(P[c]@Y%p==0))
                for k in ok:
                    k=int(k)
                    if k in jset or k in dead:continue
                    ct['candidates']+=1
                    res,status=pencil([D[t] for t in (u,v,k)])
                    if status:ct[status]+=1
                    if not res:continue
                    dead.update([u,v,k]);new.extend(res);S.append([ax,u,v,k]);print('split',f.name,S[-1],flush=True);break
    if S:
        V=[x for i,x in enumerate(D) if i not in dead]+new
        name='x'.join(map(str,dims))+f'_m{len(V)}_pencil3_shared_Q.txt.gz';write(BASE/name,dims,V)
        print('scheme',name,flush=True)
    print(f.name,dict(ct),flush=True)
    return dict(file=f.name,counts=dict(ct),splits=S)

if __name__=='__main__':
    files=[Path(z) for z in sys.argv[1:]] or sorted((OLD/'schemes').glob('*_Q.txt.gz'),key=lambda f:int(f.name.split('_')[1][1:]))[:12]
    result=[run(f) for f in files]
    with (BASE/('C-FMM-15-pencil3-shared-'+str(len(files))+'.json')).open('x') as out:json.dump(result,out,indent=2);out.write('\n')
