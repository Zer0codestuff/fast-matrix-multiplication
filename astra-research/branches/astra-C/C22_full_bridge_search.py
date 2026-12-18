"""Full-support C17 search via a B-plane screen; avoids all-pairs projective incidence storage."""
from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path
import json,sys,os
import numpy as np
from lita_exact_block_rank import read,write,BASE
from lita_triangle_bridge import try_bridge
from lita_pencil4 import wedge,project,p

def run(f,avoid=0):
    dims,D=read(f);P=[project(D,a,np.random.default_rng(893521+47*a)) for a in range(3)]
    dead=set();new=[];log=[];cnt=Counter();N=len(D)-avoid
    for ax in range(3):
        paired=[(ax+1)%3,(ax+2)%3];G=defaultdict(list)
        for i,row in enumerate(D[:N]):G[row[1+ax]].append(i)
        ug=list(G.values());rows=[v[0] for v in ug];ig={k:z for z,k in enumerate(rows)}
        LA=P[ax][rows,:3];cnt['groups']+=len(G)
        for b,c in [paired,paired[::-1]]:
            pairs=[];L=[]
            for k,group in enumerate(ug):
                for i,j in combinations(group,2):
                    if D[i][b+1]==D[j][b+1] or D[i][c+1]==D[j][c+1]:continue
                    w=wedge(P[b],i,j)
                    if not w.any():cnt['zero_projections_B']+=1;continue
                    pairs.append((i,j,k));L.append(w)
            if not L:continue
            L=np.array(L);R=L[:,::-1]*[1,-1,1,1,-1,1];cnt['pair_planes']+=len(L)
            for i,(r,s,g) in enumerate(pairs):
                if r in dead or s in dead:continue
                js=np.flatnonzero(R[i+1:]@L[i]%p==0)+i+1
                for j0 in js:
                    t,u,h=pairs[j0]
                    if g==h or t in dead or u in dead:continue
                    cp=np.cross(LA[g],LA[h])%p
                    if not cp.any():cnt['zero_projections_A']+=1;continue
                    ks=np.flatnonzero(LA@cp%p==0)
                    for k in ks:
                        if k in (g,h) or dead.intersection(ug[k]):continue
                        T=[(r,s),(t,u),ug[k]]
                        V=[[(D[i][0],D[i][1+ax],D[i][1+b],D[i][1+c]) for i in v] for v in T]
                        cnt['proposed']+=1
                        match=try_bridge(*V,cnt)
                        if not match and os.getenv('C22_PENCIL_FALLBACK')=='1' and len(V[2])==1:
                            from C22_pencil_fallback import run_pencil
                            match,local_dims,status=run_pencil(V[0]+V[1]+V[2]);cnt['pencil_'+str(local_dims)+'_'+status]+=1
                        if not match:continue
                        for w,x,y,z in match:
                            U=[None,None,None];U[ax],U[b],U[c]=x,y,z;new.append((w,*U))
                        ids=[*T[0],*T[1],*T[2]];dead.update(ids);log.append((ax,b,ids));print(f.name,log[-1],flush=True);break
                    else:continue
                    break
    if log:
        Y=[u for i,u in enumerate(D) if i not in dead]+new
        fn='x'.join(map(str,dims))+f'_m{len(Y)}_C22_full_from{len(D)}_Q.txt.gz';out=BASE/fn
        if not out.exists():write(out,dims,Y)
        print('VERIFICATION REQUIRED',fn,flush=True)
    return dict(file=f.name,counts=dict(cnt),steps=log)

if __name__=='__main__':
    avoid=int(sys.argv[1]);D=[]
    for q in sys.argv[2:]:
        z=run(Path(q),avoid);print(z,flush=True);D.append(z)
    with (BASE/('C-FMM-23-'+('with-pencil-' if os.getenv('C22_PENCIL_FALLBACK')=='1' else '')+'full-bridge-'+str(avoid)+'-'+str(len(D))+'.json')).open('x') as q:json.dump(D,q,indent=2);q.write('\n')
