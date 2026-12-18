"""Do the two dormant odd-source terms give any latent one-factor direction beyond gamma?"""
from pathlib import Path
from time import perf_counter
from itertools import product
import sys,json
from five_cut_transport import HERE,ROOT,construct
from verify_odd_LITA_uniform_orbit_samples import trace,allow_gamma
from scout_E35_odd_defect_pair_kernels import rank


def data(d,p):
    n=2*d+1;t0=perf_counter();U=construct.read_lita(ROOT/'.local/ref/lita_odd.py',odd=True);U._check_dimension=lambda n:None;allow_gamma(U);ctx=U._Coordinates(n);views=(U._View(ctx),)*3;A=[];K=[]
    for X,T in trace(U,d):
        for g,D in zip(T,X(ctx,views),strict=True):
            W=[[(i,c%p) for i,c in V.items() if i>=0 and c%p] for V in D];A.append(W);K.append(g)
    Q=[]
    for j in range(3):
        I=[i for i,V in enumerate(A) if all(V[x] for x in range(3) if x!=j)];Z=([A[i] for i in I],[K[i] for i in I]);q=[K[i] for i in I if not A[i][j]];assert len(q)==2,(j,q);print('phase',j,'terms',len(I),'dormant',q,'seconds',round(perf_counter()-t0,1),flush=True);Q.append(Z)
    return Q

def run(d,p):
    Q=data(d,p);D=[]
    for m in (0,3):
        for j in range(3):D.append(rank(d,m,j,Q[j],p,raw=True))
        (HERE/f'E36-odd-gamma-dormant-pair-kernels-d{d}-p{p}.json').write_text(json.dumps(D,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
