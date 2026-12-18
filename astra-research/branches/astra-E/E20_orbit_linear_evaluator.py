"""Rebase E20 form evaluations on shared row/column/diagonal aggregates."""
from collections import Counter,defaultdict
from itertools import product
from pathlib import Path
from random import Random
from time import perf_counter
import gzip,json
from merge_weighted_pairs_exact import load,read
from scout_one_vertex_pair_kernels import trace_post_e20
from replay_global_pair_kernel import remaining
HERE=Path(__file__).resolve().parent

class Leg:
    def __init__(self,a,b,d):
        self.a=a;self.b=b;self.d=d;self.S=list(range(5,d-1));self.Q=set(self.S)
        self.L={k:i for i,k in enumerate(a)};self.R={k:i for i,k in enumerate(b)}
    def key(self,p):
        i,j=divmod(p,len(self.b));return self.a[i],self.b[j]
    def bound(self,i,j):
        return self.L[i]*len(self.b)+self.R[j]
    def prof(self,p,A):
        i,j=self.key(p);a,u=divmod(i,self.d);b,v=divmod(j,self.d)
        x=int(u in self.Q and u not in A);y=int(v in self.Q and v not in A)
        if not (x or y):return ('E',p)
        if x and y:return ('D' if u==v else 'O',a,b)
        return ('C',a,j) if x else ('R',i,b)
    def data(self,tag):
        k,*t=tag;d=self.d;S=self.S
        if k=='E':return [t[0]]
        if k=='C':a,j=t;return [self.bound(a*d+u,j) for u in S]
        if k=='R':i,b=t;return [self.bound(i,b*d+v) for v in S]
        if k=='D':a,b=t;return [self.bound(a*d+x,b*d+x) for x in S]
        if k=='O':a,b=t;return [self.bound(a*d+x,b*d+y) for x in S for y in S if x!=y]
        raise ValueError(k)
    def rebase(self,P,A):
        res=Counter();d=self.d
        def k(c,i):return ('E',i)
        for tag,z in P.items():
            res[tag]+=z;k0,*u=tag
            if k0=='E':continue
            if k0 in ('C','R'):
                k,l=u
                for a in A:
                    w=self.bound(k*d+a,l) if k0=='C' else self.bound(k,l*d+a)
                    res['E',w]-=z
            if k0=='D':
                a,b=u
                for x in A:res['E',self.bound(a*d+x,b*d+x)]-=z
            if k0=='O':
                a,b=u
                for x in A:
                    res['R',a*d+x,b]-=z
                    res['C',a,b*d+x]-=z
                    res['E',self.bound(a*d+x,b*d+x)]+=2*z
                for x,y in product(A,repeat=2):
                    if x!=y:res['E',self.bound(a*d+x,b*d+y)]+=z
        return {k:z for k,z in res.items() if z}
    def form(self,F,A,check=True):
        P={};count=Counter();frees=len(self.S)-len(A)
        for i,v in F:
            B=self.prof(i,A)
            if B in P:assert P[B]==v,(F,A,B)
            P[B]=v;count[B]+=1
        assert all(v==(1 if k[0]=='E' else frees*(frees-1) if k[0]=='O' else frees) for k,v in count.items())
        return self.rebase(P,A)
    def precompute(self,Q):
        K=set(k for k in Q if k[0]!='E')
        # One O sum uses row totals and the corresponding diagonal.
        for k,a,b in [k for k in K if k[0]=='O']:
            K.add(('D',a,b));K.update(('R',a*self.d+x,b) for x in self.S)
        return sum(len(self.S) if k[0]=='O' else len(self.S)-1 for k in K),K

def run():
    d=27;N=60000;T=trace_post_e20(d);R=remaining(d);L=[Leg(R[j],R[(j+1)%3],d) for j in range(3)];rng=Random(87)
    X=[[rng.randrange(-5,6) for i in range(len(q.a)*len(q.b))] for q in L]
    K=[set() for q in L];G=[{} for q in L];old=Counter();new=Counter();multiplications=Counter();oldmul=Counter();t0=perf_counter();old_fixed=Counter();new_fixed=Counter()
    def eval(j,t):
        if t not in G[j]:G[j][t]=sum(X[j][p] for p in L[j].data(t))
        return G[j][t]
    p=HERE/'49x54x53_m60246_Q_global_marked_drop.txt.gz'
    with gzip.open(p,'rt') as s:
        shape,n=load(s);assert n==len(T)
        for i,T0 in enumerate(s):
            _,V=read(T0);A=set(T[i][0][1])&L[0].Q
            for j,F in enumerate(V):
                C=L[j].form(F,A);old[j]+=len(F)-1;new[j]+=len(C)-1;K[j].update(C)
                old_fixed[j,len(A)]+=len(F)-1;new_fixed[j,len(A)]+=len(C)-1
                oldmul[j]+=sum(abs(c)>1 for p,c in F);multiplications[j]+=sum(abs(c)>1 for c in C.values())
                assert sum(eval(j,k)*v for k,v in C.items())==sum(X[j][p]*v for p,v in F),(i,T[i],j)
            if (i+1)%10000==0:print('checked',i+1,round(perf_counter()-t0,1),flush=True)
    records=[]
    for j in range(3):
        prep,U=L[j].precompute(K[j]);r=dict(mode=j,original_additions=old[j],rebased_additions=new[j],shared_precompute_additions=prep,
            gain=old[j]-new[j]-prep, original_scalar_muls=oldmul[j],rebased_scalar_muls=multiplications[j],aggregate_count=len(U),
            by_active=[dict(active=k,old=old_fixed[j,k],new=new_fixed[j,k]) for k in range(4)])
        records.append(r);print(r,flush=True)
    (HERE/'d27-E20-orbit-linear-evaluator.json').write_text(json.dumps(dict(shape=shape,products=n,mode_results=records,independent_noncommuting_check='each linear form exact at one deterministic shared integer vector and equality fibre counts exact',seconds=round(perf_counter()-t0,1)),indent=2))
if __name__=='__main__':run()
