"""Deterministic algebraic witness for one/two/three odd defect completions."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from time import perf_counter
from math import gcd
import gzip,hashlib,json,sys
from five_cut_transport import HERE,ROOT,construct
from verify_odd_LITA_uniform_orbit_samples import trace,allow_gamma
from solve_B1_quadratic_orbit_completion import System
from scout_E28_with_B_oblique_crop import apply
from merge_weighted_pairs_exact import normalize


def keys(d,leg,drop_cube,anchor_pair=(0,1),improved=False):
    a,b=anchor_pair;assert a<b<d-1
    z=[('edge',(a,j),1) for j in range(d-1) if j!=a]+[('vert',(a,),2) if improved else ('edge',(a,b),2),('boundary',(a,),16)]
    if not drop_cube:z.append(('column',(d,0),1) if improved else ('cube',(a,b,d),0))
    def move(t):
        x,y,k=t
        if x=='cube':return t
        return x,y,k-k%3+(k+2-leg)%3 if x in ('edge','vert','column') else 15+(k-15+2-leg)%3
    return {move(t) for t in z}


def run(n,mask,disjoint=False,improved=False,fresh_gamma=False):
    start=perf_counter();d=n//2;t=d-2;U=construct.read_lita(ROOT/'.local/ref/lita_odd.py',odd=True);U._check_dimension=lambda n:None;ctx=U._Coordinates(n);anchors=[(0,1)]*3
    if fresh_gamma:
        allow_gamma(U);views=tuple(U._View(ctx,(2,3),False) for _ in range(3))
        def gamma_zero(c):
            v=U._View(c,(2,3),False);g=v.gamma;v.gamma=U._Form()
            v.a=[x-g for x in v.a];v.b=[x+g for x in v.b];v._entries={}
            v.row_sums={b:tuple(U._sum(c.weight(k)*v.entry(b,i,k) for k in range(d+1)) for i in range(d+1)) for b in (0,3)}
            v.column_sums={b:tuple(U._sum(c.weight(k)*v.entry(b,k,i) for k in range(d+1)) for i in range(d+1)) for b in (0,3)}
            return v
        views=(gamma_zero(ctx),*views[1:])
    elif disjoint:
        assert mask in ((0,1),(0,1,2)) and d>=2*len(mask)+1
        anchors[0]=(2,3)
        if len(mask)==3:anchors[1]=(4,5)
        allow_gamma(U);views=tuple(U._View(ctx,u,False) for u in anchors)
    else:views=(U._View(ctx),)*3
    P,Q=construct.odd_basis(n)
    L=[[(j,int(v)) for j,v in enumerate(r) if v] for r in P];K=[[(j,int(v)) for j,v in enumerate(r) if v] for r in Q];E=[];T={};S=[n]*3
    for X0,tags in trace(U,d):
        for g,A in zip(tags,X0(ctx,views),strict=True):
            if not all(A):continue
            D=[]
            for k,V in enumerate(A):
                W=defaultdict(int)
                for i,w in V.items():
                    a,b=divmod(i,n)
                    for (u,p0),(v,q0) in product(L[a],K[b]):W[u*n+v]+=w*p0*q0
                D.append({i:x for i,x in W.items() if x})
            T[g]=len(E);E.append(D)
    print('source terms',len(E),'sec',round(perf_counter()-start,1),flush=True);record=[]
    for ax in mask:
        left=(ax+2)%3;row_before=S[ax];c=S[left];N=S[ax];assert N==n
        J=keys(d,left,c<n,anchors[left],improved);plan=System()
        base=[]
        for i,E0 in enumerate(E):
            R=E0[left];Z={j//N:F(v) for j,v in R.items() if j%N==N-1};W={j//N*(N-1)+j%N:F(v) for j,v in R.items() if j%N!=N-1};base.append((Z,W));
        for g in sorted(J):
            idx=T[g];z,w=base[idx];t0,q=plan.add(z,{i:-v for i,v in w.items()},g);assert t0==1,(n,ax,g,q)
        H=plan.solution(c);selected=0
        for i,E0 in enumerate(E):
            old=E0[ax];E0[ax]={j:v for j,v in old.items() if j//S[(ax+1)%3]!=row_before-1}
            Z,W=base[i];W=dict(W)
            for j,v in Z.items():apply(H[j],v,W)
            E0[left]=W
        S[ax]-=1;n0=sum(all(E0) for E0 in E);record.append(dict(axis=ax,phase_of_completion=left,selected=sorted(J),selected_rank=len(plan.R),products_after=n0,shape=list(S)))
        print('crop',ax,S,'chosen',len(J),'products',n0,'sec',round(perf_counter()-start,1),flush=True)
    A0={i:t for t,i in T.items()};R=[];taglist=[];Z=Counter()
    for i,W in enumerate(E):
        if not all(W):Z[A0[i][0],tuple(j for j,U in enumerate(W) if not U)]+=1;continue
        w=F(1,(t*ctx.grid)**3);V=[]
        for U in W:
            h,V0=normalize({i:F(v) for i,v in U.items()});assert V0;w*=h;V.append(V0)
        R.append((w,V));taglist.append(A0[i])
    F0=HERE/('x'.join(map(str,S))+f'_m{len(R)}_Q_odd_LITA_E39-gammaA0-defect-fill.txt.gz');h=hashlib.sha256()
    with gzip.GzipFile(filename=str(F0),mode='wb',mtime=0,compresslevel=5) as z:
        def put(b):z.write(b);h.update(b)
        put(('FMMQ1 '+' '.join(map(str,(*S,len(R))))+'\n').encode())
        for w,V in R:
            U=[w.numerator,w.denominator]
            for Q0 in V:U.extend([len(Q0),*(c for r in Q0 for c in r)])
            put((' '.join(map(str,U))+'\n').encode())
    out=dict(N=n,d=d,shape=S,original_rank=len(E),products=len(R),rank_formula_expectation=len(E)-({1:2*d*(d+1)+4*d+int(fresh_gamma),2:4*d*(d+1)+6*d+2*int(fresh_gamma),3:6*d*(d+1)+6*d+3*int(fresh_gamma)} if improved else {1:2*d*(d+2)+1,2:4*d*(d+1)+3*d+(2 if disjoint else 1),3:6*d*(d+1)+3*d+(4 if disjoint else 1)})[len(mask)],states=record,anchors=anchors,fresh_gamma=fresh_gamma,
        drop_profile=[[a,b,v] for (a,b),v in sorted(Z.items())],sha256_uncompressed=h.hexdigest(),artifact=F0.name,runtime_seconds=perf_counter()-start)
    p=HERE/f'E39-gammaA0-odd-successive-defect-completion-n{n}-mask{"".join(map(str,mask))}{"-disjoint" if disjoint else ""}{"-vertex" if improved else ""}{"-fresh-gamma" if fresh_gamma else ""}.json';p.write_text(json.dumps(out,indent=2)+'\n');(HERE/(F0.name.removesuffix('.txt.gz')+'-tags.json')).write_text(json.dumps(taglist)+'\n');print({k:v for k,v in out.items() if k!='states'},flush=True)
if __name__=='__main__':run(int(sys.argv[1]),tuple(map(int,sys.argv[2])),'disjoint' in sys.argv,'vertex' in sys.argv,'fresh-gamma' in sys.argv)
