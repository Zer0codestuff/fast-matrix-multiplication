"""Recover the eighth same-axis cut pivots after the certified seventh homogeneous cut."""
from pathlib import Path
from collections import Counter
import sys,json
import numpy as np
from C22_pair_optimize import BASE,wire_read
from lita_multi_cut import choose
from C22_symbolic_six import E_symbolic,E_labels
from C22_symbolic_mine_A import as_tuple
from C22_six_cut_parametric import labels

def run(n,mode):
    n0=n-7;glob=f'{n0}x{n}x{n}_m*_C22_seventh-0-*-row_Q.txt.gz';f=sorted(BASE.glob(glob),key=lambda p:int(p.name.split("_")[1][1:]));assert f,f
    ds,D=wire_read(f[0]);d=n//2;A=labels(d);Z=E_labels(d);
    L=[json.loads((BASE/f).read_text())['deaths'] for f in ('C-FMM-26-symbolic-six-k3.json','C-FMM-27-symbolic-seventh.json')];K={as_tuple(q) for l in L for q,ax,v in l};
    border={A['B',r,j] for r in (0,2,3) for j in [14,16,15,23,0]};ghost={A['E',1,4,j] for j in (4,5,9,11)};ids=[i for i,z in enumerate(Z) if i not in border|ghost and E_symbolic(z,d) not in K]+list(range(-1,-13,-1));assert len(D)==len(ids),(n,len(D),len(ids))
    q=n0-2 if mode=='row' else 0;F=np.zeros((len(D),n0*n),dtype=np.int64);direct=np.zeros(len(D),dtype=bool)
    for i,r in enumerate(D):
        A0=r[1];C0=r[3];
        if mode=='row':F[i,list(A0[::2])]=A0[1::2];direct[i]=any(a%n0!=q for a in C0[::2]);
        else:
            for k,v in zip(C0[::2],C0[1::2]):u,w=divmod(k,n0);F[i,w*n+u]=v
            direct[i]=any(a//n!=q for a in A0[::2]);
    args=[j for j in range(q*n,(q+1)*n)];active=np.any(F[:,args],axis=1);ext=np.flatnonzero(active & ~direct).tolist();P,k,X=choose(F,args,ext,direct,'greedy');
    def vtag(j,seen):
        if j==d-2 and mode=='row':return 'K'
        if j==d-1:return 'L'
        if j==d:return 'X'
        if j<5:return 'f'+str(j)
        return 'v'+str(seen.setdefault(j,len(seen)))
    def mytag(T):
        z,V,h=T
        def R(U):
            seen={};return tuple(vtag(x,seen) for x in U)
        u=min(R(V[i:]+V[:i]) for i in range(3)) if z=='triangle_cube' else R(V)
        return z,u,h
    native=[ids[i] for i in P];tags=[mytag(Z[k]) if k>=0 else ('fresh',(int((-k-1)//4),),int((-k-1)%4)) for k in native];
    log=dict(n=n,mode=mode,input=f[0].name,direct=int((~direct).sum()),q=q,pivot_ids=native,tagged=[[p,i] for p,i in zip(tags,native)],fixed=sum(1 for p in tags if p[0]=='fresh' or not any(str(v).startswith('v') for v in p[1])),greedy_extras=X,raw_effect_count=len(ext));
    (BASE/f'C-FMM-28-eighth-pivot-orbits-n{n}-{mode}.json').write_text(json.dumps(log,indent=2)+'\n');print({k:v if k not in ('tagged','pivot_ids') else len(v) for k,v in log.items()},flush=True);print(Counter(tags),flush=True)

if __name__=='__main__':
    for n in sys.argv[2:]:run(int(n),sys.argv[1])
