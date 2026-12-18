"""Optimize the odd defect free-column equations as weighted exact affine incidences."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from time import perf_counter
from random import Random
import sys,json
from five_cut_transport import HERE,ROOT,construct
from verify_odd_LITA_uniform_orbit_samples import trace
from solve_B1_quadratic_orbit_completion import System
from scout_E28_with_B_oblique_crop import apply


def data(n):
    start=perf_counter();d=n//2;U=construct.read_lita(ROOT/'.local/ref/lita_odd.py',odd=True);U._check_dimension=lambda n:None;ctx=U._Coordinates(n);views=(U._View(ctx),)*3;P,Q=construct.odd_basis(n)
    L=[[(j,int(v)) for j,v in enumerate(r) if v] for r in P];K=[[(j,int(v)) for j,v in enumerate(r) if v] for r in Q];Z=defaultdict(list);S=[];never=Counter();stats=Counter()
    for X0,tags in trace(U,d):
        for g,E in zip(tags,X0(ctx,views),strict=True):
            if not all(E) or g[0]=='column' and g[2] in (0,3):continue
            W=defaultdict(int)
            for i,w in E[2].items():
                a,b=divmod(i,n)
                for (u,p0),(v,q0) in product(L[a],K[b]):W[u*n+v]+=w*p0*q0
            h={i//n:F(z) for i,z in W.items() if z and i%n==n-1};V={i//n*(n-1)+i%n:F(z) for i,z in W.items() if z and i%n!=n-1}
            deg=len(set(x for x in g[1] if 2<=x<d-1))
            if not h:
                if not V:S.append(g)
                else:never[deg]+=1
                continue
            c=h[min(h)];R=tuple(sorted((i,x/c) for i,x in h.items())),tuple(sorted((i,-x/c) for i,x in V.items()))
            Z[R].append(g);stats[deg]+=1
    print('d',d,'groups',len(Z),'protected automatically',len(S),'adjustable',dict(stats),'constant live',dict(never),'sec',round(perf_counter()-start,1),flush=True)
    return Z,S


def run(n,tries):
    t0=perf_counter();d=n//2;Z,S=data(n);R=list(Z);F0=[(dict(U),dict(V)) for U,V in R];W=[len(Z[r]) for r in R];a=range(len(R));N=len(R);M=[(0,[i for i in a if not R[i][1]])];rv=Random(61193+d)
    rank_info=Counter(W);print('eq weights',dict(sorted(rank_info.items())),'max',max(W),flush=True)
    orders=[('shortest',sorted(a,key=lambda i:(len(R[i][0]),-W[i],i))),('heaviest',sorted(a,key=lambda i:(-W[i],len(R[i][0]),i))),('longest',sorted(a,key=lambda i:(-len(R[i][0]),-W[i],i))),('last',list(reversed(list(a))))]
    for k in range(tries):
        pth=rv.randrange(10);T0=list(a);rv.shuffle(T0)
        if pth<3:T0.sort(key=lambda i:-W[i]);
        elif pth<6:T0.sort(key=lambda i:len(R[i][0])-W[i]);
        orders.append((f'perm-{k}',T0))
    best=0;ans=[]
    for oi,(name,U) in enumerate(orders):
        Q=System();picked=[]
        for i in U:
            h,V=F0[i];Z0=Q.add(h,V,i)
            if Z0[0]>0:
                picked.append(i)
                if len(picked)==d+1:break
        if len(picked)!=d+1:print('lower lambda rank',len(picked),flush=True)
        states=[0]*N;X=Q.solution(n);v=0;C=[]
        for i,(h,V) in enumerate(F0):
            U=dict(V)
            for j,w in h.items():apply(X[j],-w,U)
            if not U:states[i]=1;v+=W[i];C.extend(Z[R[i]])
        if v>best:
            best=v;Q0=dict(name=name,new_zeros=v,total_zeros=v+len(S),selected_labels=[Z[R[i]][0] for i in picked],killed_labels=C,fill=[[(j,str(x)) for j,x in sorted(V.items())] for V in X]);ans.append(Q0)
            print('best',name,'kills',v,len(S),'sec',round(perf_counter()-t0,1),flush=True)
        if oi%20==0:print('tested',oi,'best',best,'sec',round(perf_counter()-t0,1),flush=True)
    (HERE/f'E35-odd-X-weighted-completion-n{n}.json').write_text(json.dumps(dict(n=n,rank=len(picked),baseline_Rodd=0,orders=len(orders),best=best,auto=len(S),incumbents=ans),indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
