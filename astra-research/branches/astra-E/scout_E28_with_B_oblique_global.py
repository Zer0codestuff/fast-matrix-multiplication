"""Look for cross-packet collisions after exact B boundary completion; no writes to B."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product,combinations
from functools import lru_cache as memo
from pathlib import Path
from time import perf_counter
import os,sys,json
from scout_E28_with_B_oblique_crop import B,HERE,circuit,section,packet,compare,norm0,apply,physical
from complete_fmm_crop import rows
from finite_e20_d13_orbit_kernel import axes
from obstruction_collision_packet_ranks import basis
from audit_E20_four_parameter_pair_kernels import ev
from rankone_slice_locus_packets import exact_rows
from merge_weighted_pairs_exact import normalize,norm


def equivariance(d,D):
    X=axes(d);i=D['deleted_coordinate'];a=list(X[0]);del a[i];c=X[2];q={uv:i for i,uv in enumerate(product(c,a))};k={uv:i for i,uv in enumerate(c)}
    row=[dict((j,F(x)) for j,x in E) for E in D['completion_rows']];b=[]
    for u,v in zip(range(6,d-1),range(7,d)):
        def swap(k):return (k[0],v if k[1]==u else u if k[1]==v else k[1])
        P=[q[swap(x),swap(y)] for x,y in product(c,a)]
        fail=sum(row[k[swap(x)]]!={P[j]:w for j,w in row[i].items()} for i,x in enumerate(c))
        if fail:b.append([u,v,fail])
    return b

def lock(A,B):
    rank=[]
    for j in range(3):
        def R(T):
            X=defaultdict(dict)
            for i,E in sorted(T.items()):
                for k,v in E[j][0].items():X[k][(-1,i)]=v
                for p,U in E[j][1].items():
                    for k,v in U.items():X[k][p,i]=v
            return X
        K,Z=R(A),R(B);S=sorted(set().union(*(E.keys() for E in K.values()),*(E.keys() for E in Z.values())))
        k=[[V.get(i,0) for i in S] for V in K.values()];z=[[V.get(i,0) for i in S] for V in Z.values()]
        a,b=len(exact_rows(k)[0]),len(exact_rows(z)[0]);print('injectivity',j,a,b,flush=True);rank.append([a,b])
    return rank

def run(d):
    t0=perf_counter();D=json.load(open(B/f'CROP-COMPLETION-E20-d{d}-COORDINATES.json'));cwd=Path.cwd();os.chdir(B)
    try:raw=circuit(d,variant='e20',meta=True)
    finally:os.chdir(cwd)
    Q=section(raw,D);shape,T,O,W,tag,_=Q;Z=equivariance(d,D);print('projected',shape,'equivariance failures',Z,'seconds',round(perf_counter()-t0,1),flush=True)
    A,_,_=packet(d,5,6,Q);A0,_,_=packet(d,5,6,(*raw[:4],raw[-1],None));ranks=lock(A0,A)
    inside=set(A);M=[[rows(t),{}] for t in T];active={i:j for i,E in A.items() for j,(U,P) in enumerate(E) if P}
    assert len(active)==sum(bool(P) for E in A.values() for U,P in E)
    lookup=defaultdict(list)
    for i,r in active.items():
        for j,(U,P) in enumerate(A[i]):
            if j==r:continue
            if U:lookup[j,norm0(U)].append(i)
    @memo(32768)
    def canonical(j,i):
        c=rows0[j](i)
        return norm0(c)
    rows0=[r for r,g in M]
    nchecked=0;alive=0;prior=Counter();new=[];points=set()
    for h in range(len(W)):
        if h in inside:continue
        y=tuple(canonical(j,O[j][h]) for j in range(3))
        if not all(y):continue
        alive+=1
        for j,v in enumerate(y):
            for i in lookup.get((j,v),()):
                r=active[i];X,P=A[i][r];U=dict(y[r]);k=tuple(norm0(X) or ())
                if k==y[r]:prior[r,j]+=1
                nchecked+=1
                for x in compare([((X,P),(U,{}))],8):
                    x=tuple(x)
                    if not any(x):continue
                    w=physical(A,i,x)
                    if not w or w[1][r]!=y[r]:continue
                    points.add(x);new.append(dict(inside=i,outside=h,variable_leg=r,second_leg=j,old_already=k==y[r],parameters=list(map(str,x)),inside_tag=tag[i],outside_tag=tag[h]))
    print('outside tested',nchecked,'prior',dict(prior),'new',len(new),'points',len(points),'seconds',round(perf_counter()-t0,1),flush=True)
    # Distinct moving packets can only intersect in 0 or 1 ordinary name.
    two=[]
    for u,v in ((5,7),(7,8)):
        X,_,_=packet(d,u,v,Q)
        def lift(T,l):
            return {i:[(U,{p+l:V for p,V in P.items()}) for U,P in E] for i,E in T.items()}
        AA=lift(A,0);BB=lift(X,8);hits=[];cases=0;bases=Counter()
        for i,E in AA.items():
          for h,H in BB.items():
            for j,k in combinations(range(3),2):
                p,q=E[j],E[k];r,s=H[j],H[k]
                if not any(F0[1] for F0 in (p,q,r,s)):continue
                if not (p[1] or r[1]) and norm0(p[0])!=norm0(r[0]):continue
                if not (q[1] or s[1]) and norm0(q[0])!=norm0(s[0]):continue
                cases+=1
                for x in compare([(p,r),(q,s)],16):
                    if not any(x):continue
                    aa=physical(AA,i,x);bb=physical(BB,h,x)
                    if not aa or not bb or aa[1][j]!=bb[1][j] or aa[1][k]!=bb[1][k]:continue
                    if norm0(p[0])==norm0(r[0]) and norm0(q[0])==norm0(s[0]):bases[j,k]+=1;continue
                    hits.append(dict(terms=[tag[i],tag[h]],legs=[j,k],parameters=list(map(str,x))))
        two.append(dict(other_pair=[u,v],candidate_systems=cases,new=hits,old=sum(bases.values())));print(two[-1],flush=True)
    out=dict(d=d,shape=shape,symmetry_failure=Z,span_ranks=ranks,outside_candidates=nchecked,outside_prior=sum(prior.values()),outside_new=new,live_outside=alive,cross_packet=two)
    (HERE/f'E28-with-B-oblique-global-scout-d{d}.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]))
