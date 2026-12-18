"""24 ordinary edges + 12 column correction products per unordered ordinary pair."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product,combinations
from pathlib import Path
from time import perf_counter
from math import gcd,lcm
import gzip,sys,json
from five_cut_transport import HERE,ROOT,construct
from verify_odd_LITA_uniform_orbit_samples import trace
from merge_weighted_pairs_exact import norm,normalize
from scout_E28_with_B_oblique_crop import reduce
from scout_edge_plus_anchored_triangles import tangent
from obstruction_collision_packet_ranks import fixed_basis,witness
from audit_E20_four_parameter_pair_kernels import audit


def data(n,u,v):
    start=perf_counter();d=n//2;U=construct.read_lita(ROOT/'.local/ref/lita_odd.py',odd=True);U._check_dimension=lambda n:None;ctx=U._Coordinates(n);views=(U._View(ctx),)*3;G=[];E=[]
    for X,T in trace(U,d):
        for g,D in zip(T,X(ctx,views),strict=True):
            if g[0] not in ('edge','column','vert','tri','cube') or set(g[1]) not in ({u,v},{u},{v},{0,u,v}):continue
            if not all(D):continue
            F0=[];w=F(1)
            for V in D:
                R,s=norm(tuple(sorted(V.items())));w*=F(s,ctx.grid);F0.append(R)
            G.append(g);E.append((w,tuple(F0)))
    print('generated',n,u,v,'terms',len(G),'seconds',round(perf_counter()-start,1),flush=True);return G,E


def slots(G,E,groups):
    K=[i for i,t in enumerate(G) if t[0] in groups];U=[E[i] for i in K];R=[fixed_basis(U,j)[1] for j in range(3)];D=[{r:i for i,r in enumerate(S)} for S in R];S=[]
    for w,V in U:
        Q=[]
        for j,P in enumerate(V):
            q,z=norm(tuple(sorted((D[j][i],c) for i,c in P if i in D[j])));Q.append(q);w*=z
        S.append((str(w),Q))
    H=reduce(dict(enumerate(U)));return K,R,S,len(H)


def run(n,u,v,mode):
    start=perf_counter();T,E=data(n,u,v);F0=[]
    for k in (['edge','column'],['edge'],['column'],['edge','column','vert'],['edge','column','tri','cube']):
        K,R,S,r=slots(T,E,k);obj=dict(groups=k,rankone_count=len(S),factor_spans=list(map(len,R)),after_merges=r,axes=R,terms=[T[i] for i in K],injected_factorization=S)
        print(k,'count',len(S),'spans',list(map(len,R)),'after pair-merge',r,flush=True)
        if k==['edge','column']:
            if mode in ('tan','all'):
                M,Z=tangent([E[i] for i in K]);obj['tangent']=M
                print('modular tangent',M['nullity_upper'],M['elementary_span'],M['excess'],flush=True)
            if mode in ('witness','all'):
                Q=witness([E[i] for i in K]);obj['lower_bound']=Q;print('witness bound',Q['lower'],flush=True)
        F0.append(obj)
    Q=HERE/f'E36-odd-edge-defect-packet-n{n}-pair{u}-{v}-{mode}.json';Q.write_text(json.dumps(F0,indent=2)+'\n');print('elapsed',round(perf_counter()-start,1),flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4])
