"""Recover the numeric seventh-cut pivots and their symbolic orbit labels."""
from pathlib import Path
from collections import Counter
import sys,json
import numpy as np
from C22_pair_optimize import BASE,wire_read
from lita_multi_cut import choose
from C22_symbolic_six import E_symbolic,E_labels
from C22_symbolic_mine_A import as_tuple
from C22_six_cut_parametric import labels

def run(n,ax=0):
    n0=n-6;f=list(BASE.glob(f'{n0}x{n}x{n}_m*_C22_symbolic_gauges2_Q.txt.gz'));assert len(f)==1,f
    ds,D=wire_read(f[0]);d=n//2;A=labels(d);Z=E_labels(d);L=json.loads((BASE/'C-FMM-26-symbolic-six-k3.json').read_text())['deaths'];K={as_tuple(q) for q,ax,v in L};
    border={A['B',r,j] for r in (0,2,3) for j in [14,16,15,23,0]};ghost={A['E',1,4,j] for j in (4,5,9,11)};ids=[i for i,z in enumerate(Z) if i not in border|ghost and E_symbolic(z,d) not in K]+list(range(-1,-13,-1));assert len(D)==len(ids)
    q=d-3 if ax==0 else d+2;shape=ds[ax];cols=ds[(ax+1)%3];F=np.zeros((len(D),shape*cols),dtype=np.int64);direct=np.zeros(len(D),dtype=bool)
    for i,r in enumerate(D):
        A0=r[ax+1];C0=r[(ax+2)%3+1];F[i,list(A0[::2])]=A0[1::2];direct[i]=any(a%shape!=q for a in C0[::2]);
    args=[j for j in range(q*cols,(q+1)*cols)];active=np.any(F[:,args],axis=1);ext=np.flatnonzero(active & ~direct).tolist();P,k,X=choose(F,args,ext,direct,'greedy');
    native=[ids[i] for i in P];tags=[E_symbolic(Z[k],d) if k>=0 else ('fresh',(int((-k-1)//4),),int((-k-1)%4)) for k in native];
    log=dict(n=n,axis=ax,input=f[0].name,direct=int((~direct).sum()),q=q,pivot_ids=native,tagged=[[p,i] for p,i in zip(tags,native)],fixed=sum(1 for p in tags if p[0]=='fresh' or not any(str(v).startswith('v') for v in p[1])),greedy_extras=X,raw_effect_count=len(ext));
    (BASE/f'C-FMM-26-seventh-pivot-orbits-n{n}{"-mixed" if ax else ""}.json').write_text(json.dumps(log,indent=2)+'\n');print({k:v if k not in ('tagged','pivot_ids') else len(v) for k,v in log.items()},flush=True);print(Counter(tags),flush=True)

if __name__=='__main__':
    ax=1 if sys.argv[1]=='mixed' else 0
    for n in sys.argv[1+ax:]:run(int(n),ax)
