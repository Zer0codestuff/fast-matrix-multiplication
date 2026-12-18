"""S4 isotypic and induced-orbit profiles of the 64-term bulk four-vertex packet."""
from collections import Counter,defaultdict
from itertools import permutations,product
import gzip,heapq,json,sys
from pathlib import Path
import numpy as np
from merge_weighted_pairs_exact import load,read
from scout_one_vertex_pair_kernels import trace_post_e20
from replay_global_pair_kernel import remaining
from obstruction_collision_packet_ranks import basis,inv
HERE=Path(__file__).resolve().parent
P=10000019
PERM=list(permutations(range(4)));PI={p:i for i,p in enumerate(PERM)};MUL=[[PI[tuple(r[v] for v in s)] for s in PERM] for r in PERM]
SIZE=[1,6,3,8,6]
CHAR=[(1,1,1,1,1),(3,1,-1,0,-1),(2,0,2,-1,0),(3,-1,-1,0,1),(1,-1,1,1,-1)]


def kclass(p):
    seen=set();s=[]
    for i in range(4):
        if i in seen:continue
        c=0;j=i
        while j not in seen:seen.add(j);c+=1;j=p[j]
        s.append(c)
    t=tuple(sorted(s));return [(1,1,1,1),(1,1,2),(2,2),(1,3),(4,)].index(t)


def matrix_profile(q,d):
    R=remaining(d);G=[{x:i for i,x in enumerate(r)} for r in R];out=[]
    for k in range(3):
        y=(k+1)%3;side=len(R[y]);F=[dict(v[k]) for w,v in q];D=sorted({i for g in F for i in g});A=[[g.get(i,0)%P for g in F] for i in D]
        rows=basis(A);W=np.array([A[i] for i in rows],dtype='int64');C=basis(W.T);assert len(C)==len(rows);N=inv(W[:,C]);trace=defaultdict(set)
        for p in PERM:
            h=[-1]*4
            for i,j in enumerate(p):h[j]=i
            def pull(x):
                c,v=divmod(x,d);return c*d+(h[v-5]+5 if 5<=v<=8 else v)
            ids=[]
            for i in rows:
                x,y0=divmod(D[i],side);a,b=pull(R[k][x]),pull(R[y][y0]);ids.append(G[k][a]*side+G[y][b])
            B=np.array([[F[j].get(i,0)%P for j in C] for i in ids],dtype='int64');t=int(np.trace(B@N%P))%P
            trace[kclass(p)].add(t if t<P//2 else t-P)
        assert len(trace)==5 and all(len(v)==1 for v in trace.values());z=[next(iter(trace[i])) for i in range(5)]
        mult=[sum(q*r*s for q,r,s in zip(h,z,SIZE))//24 for h in CHAR];assert all(v>=0 for v in mult) and sum(h[0]*i for h,i in zip(CHAR,mult))==len(rows)
        out.append(dict(factor=k,dim=len(rows),character=z,multiplicities=mult))
    return out


def closure(S):
    H=set(S)|{0}
    while True:
        G=H|{MUL[a][b] for a in H for b in H}
        if H==G:return frozenset(H)
        H=G


def subgroups():
    G={frozenset({0})};todo=list(G)
    while todo:
        H=todo.pop()
        for g in range(24):
            if g in H:continue
            J=closure(H|{g})
            if J not in G:G.add(J);todo.append(J)
    return G


def orbit_modes():
    HS=subgroups();R=defaultdict(set)
    for H in HS:
        opts=[H]+[N for N in HS if N<H and 2*len(N)==len(H)]
        for N in opts:
            z=[1 if a in N else -1 for a in H]
            m=tuple(sum(t[kclass(PERM[a])]*b for a,b in zip(H,z))//len(H) for t in CHAR)
            d=24//len(H);assert sum(q[0]*h for q,h in zip(CHAR,m))==d;R[d].add(m)
    return R


def dijkstra(target,R):
    Q=[(d,r) for d,z in R.items() for r in z];o=(0,)*5;S={o:0};heap=[(0,o)]
    while heap:
        n,t=heapq.heappop(heap)
        if n!=S[t]:continue
        if t==tuple(target):return n
        for d,r in Q:
            h=tuple(min(z,x+y) for z,x,y in zip(target,t,r));b=n+d
            if b<S.get(h,10000000):S[h]=b;heapq.heappush(heap,(b,h))


def run():
    d=27;p=HERE/'49x54x53_m60246_Q_global_marked_drop.txt.gz';R=trace_post_e20(d);D={k for k,(u,v) in enumerate(R) if len(set(u[1]))==3 and set(u[1])<=set(range(5,9))};assert len(D)==64;Q=[]
    with gzip.open(p,'rt') as s:
        load(s)
        for i,L in enumerate(s):
            if i in D:Q.append(read(L))
    A=matrix_profile(Q,d);OR=orbit_modes();B=[dijkstra(x['multiplicities'],OR) for x in A];ans=dict(steps=A,orbit_module_lower_by_leg=B,rank_lower=max(B),orbits={d:sorted(s) for d,s in OR.items()},source_terms=sorted(D))
    print(A,'orbit module lower bound',B,flush=True);(HERE/'d27-bulk-tetrahedron-s4-profile.json').write_text(json.dumps(ans,indent=2))

if __name__=='__main__':run()
