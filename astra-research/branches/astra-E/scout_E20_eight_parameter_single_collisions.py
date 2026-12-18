"""Find new isolated shared factors along the exact eight-parameter mixed family."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product,combinations
from pathlib import Path
from time import perf_counter
import gzip,json
from sympy import Matrix,Poly,QQ,symbols
from merge_weighted_pairs_exact import load,read,norm,normalize
from solve_E20_four_parameter_edge_family import linear_solve
from rankone_slice_locus_packets import exact_rows
HERE=Path(__file__).resolve().parent
scale=symbols('q')

def candidate(X,V,Y,W,pmax):
    h=sorted(set(V)|set(W));d=len(h);D=set(X)|set(Y)|set().union(*(q.keys() for q in (*V.values(),*W.values())))
    if not h:return []
    A=[[V[p].get(k,0) if p in V else 0 for p in h]+[X.get(k,0)] for k in D]
    B=[[W[p].get(k,0) if p in W else 0 for p in h]+[Y.get(k,0)] for k in D]
    c=F(1);initial=None
    for z in (1,2,-1,-2,3,4,5,6):
        E=[[a-z*b for a,b in zip(u,v)] for u,v in zip(A,B)]
        S,_=exact_rows(E)
        if initial is None or len(S)>initial[0]:initial=(len(S),z,E)
    r,z,E=initial
    f=linear_solve([list(q[:-1])+[-q[-1]] for q in E],d,[])
    if f:
        # Compatible at a rational test point. Also look at nearby scales.
        roots=[F(k) for k in (-3,-2,-1,1,2,3)]
    else:
        # For a compatible exceptional scale the generic rank-(r) augmented
        # pencil must drop. Extract one witnessed nonzero r-minor.
        Q,_=exact_rows(E);idx=[];U=[]
        for i,q in enumerate(E):
            W0,_=exact_rows(U+[q])
            if len(W0)>len(U):idx.append(i);U=W0
            if len(idx)==r:break
        V0=[];cols=[]
        for j,q in enumerate(zip(*U)):
            W0,_=exact_rows(V0+[q])
            if len(W0)>len(V0):V0=W0;cols.append(j)
            if len(cols)==r:break
        assert len(cols)==r
        M=Matrix([[A[i][j]-scale*B[i][j] for j in cols] for i in idx]);p=M.det();assert p
        roots=[F(int(x.p),int(x.q)) for x in Poly(p,scale,domain=QQ).ground_roots() if x]
    out=[]
    for z in roots:
        Q=[list(a-z*b for a,b in zip(U[:-1],V0[:-1]))+[z*V0[-1]-U[-1]] for U,V0 in zip(A,B)]
        for x in linear_solve(Q,d,[]):
            R=[F(0)]*pmax
            for i,t in zip(h,x):R[i]=t
            if any(R):out.append(tuple(R))
    return out

def run():
    t0=perf_counter();s=json.load(open(HERE/'d27-E20-two-anchor-edge-swap-closed-family.json'));I=set(s['ids']);G={}
    with gzip.open(HERE/s['source'],'rt') as f:
        shape,n=load(f)
        G={i:read(L0) for i,L0 in enumerate(f) if i in I}
    A={i:[(dict(U),{}) for U in V] for i,(w,V) in G.items()}
    for p,D in enumerate(s['directions']):
        for i,j,H in D:A[i][j][1][p]={k:F(q) for k,q in H}
    pnum=len(s['directions']);discover=set();tested=set();data=[]
    for i,h in combinations(sorted(I),2):
        for j in range(3):
            X,V=A[i][j];Y,W=A[h][j]
            if not (V or W):continue
            u0=norm(tuple(sorted(X.items())))[0];v0=norm(tuple(sorted(Y.items())))[0]
            if u0==v0:continue
            for p in candidate(X,V,Y,W,pnum):
                tested.add(p);Q=[]
                for U,E in ((X,V),(Y,W)):
                    S=defaultdict(F,U)
                    for k,g in E.items():
                        for j0,q in g.items():S[j0]+=p[k]*q
                    _,T=normalize({k:v for k,v in S.items() if v})
                    if not T:break
                    Q.append(norm(T)[0])
                if len(Q)!=2 or Q[0]!=Q[1]:continue
                q=i,h,j,p
                if q in discover:continue
                discover.add(q)
                data.append(dict(pair=(i,h),mode=j,parameters=list(map(str,p))))
    (HERE/'d27-E20-eight-parameter-new-single-collisions.json').write_text(json.dumps(dict(new_collisions=len(discover),points=len(tested),discoveries=data),indent=2))
    print('nonoriginal collisions',len(discover),'points',len(tested),'seconds',round(perf_counter()-t0,1),flush=True)
if __name__=='__main__':run()
