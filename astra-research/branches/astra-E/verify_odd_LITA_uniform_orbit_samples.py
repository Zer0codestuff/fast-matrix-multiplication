"""Exact orbit coefficient verification for odd LITA at arbitrarily many d samples."""
from collections import Counter
from fractions import Fraction as F
from itertools import product,permutations,combinations
from pathlib import Path
from time import perf_counter
from math import prod
import subprocess,sys,json
from five_cut_transport import HERE,ROOT,construct
M0=9


def trace(U,d):
    """Use raw family loop labels before the upstream zero-row filter."""
    L=list(range(d+1));D=list(range(d));R=[]
    a=[]
    for tri in combinations(L,3):
        for i,j,k in permutations(tri):
            for b in (0,1):
                if i<j<k or k<j<i:a.append(('cube',(i,j,k),b))
                a.append(('tri',(i,j,k),b))
    R.append((U._triangle_terms,a));R.append((U._edge_terms,[('edge',(i,j),s) for x,y in combinations(D,2) for i,j in ((x,y),(y,x)) for s in range(12)]))
    R.append((U._vertex_terms,[('vert',(i,),s) for i in D for s in range(6)]));R.append((U._boundary_terms,[('boundary',(i,),s) for i in D for s in range(28)]));R.append((U._center_terms,[('center',(),s) for s in range(9)]));
    R.append((U._column_correction_terms,[('column',(i,j),s) for i in L for j in L if i!=j for s in range(6)]));return R


def label(i,d):return i if i in (0,1) else 2 if i==d else i+1

def canon(t,d):
    k,V,s=t
    def rep(Q):
        D={};return tuple(label(a,d) if a in (0,1,d) else D.setdefault(a,3+len(D)) for a in Q)
    W=min(rep(V[i:]+V[:i]) for i in range(3)) if k=='cube' else rep(V)
    return k,W,s


def setup(d,U,formal=False):
    N=2*d+1;K=d+1;m=d-2;c=U._Coordinates(N);views=(U._View(c),)*3;Z={};cnt=Counter();tt=[];zeros=[];total_live=0
    for f,labels in trace(U,d):
        for t,Q in zip(labels,f(c,views),strict=True):
            if all(Q):total_live+=1
            else:zeros.append((t,tuple(i for i,f in enumerate(Q) if not f)))
            v=canon(t,d);cnt[v]+=1
            if v not in Z:Z[v]=(t,Q)
    for k,j in sorted(cnt.items()):
        t,Q=Z[k];n=len({x for x in k[1] if x>=3});sigma=3 if k[0]=='cube' and n==3 else 1
        assert j*sigma==prod(m-i for i in range(n)),(d,k,j,n,sigma)
        V=tuple(label(i,d) for i in t[1]);assert all(i<3+M0 for i in V)
        mask=sum(1<<(i-3) for i in set(V) if i>=3)
        def scalar(i):
            k,j=divmod(i,K)
            if j not in (0,1,d) and label(j,d)>=3+M0:return None
            return 2*label(j,d)+k
        X=[]
        for E in Q:
            G=[]
            for h,v in E.items():
                if h==-1:a=b=31
                else:
                    i,j=divmod(h,N);a,b=scalar(i),scalar(j)
                if a is not None and b is not None and v:
                    assert abs(v)<2**63
                    G.append([a,b,v])
            X.append(G)
        tt.append((sigma,mask,X))
    assert total_live==U.lita_odd_rank(N)+(6 if formal else 0) and len(zeros)==(0 if formal else 6),zeros
    inp=[f'{d} {c.grid} {len(tt)}']
    for s,mask,E in tt:
        inp.append(f'{s} {mask}')
        for G in E:inp.append(str(len(G))+' '+' '.join(str(v) for U0 in G for v in U0))
    return '\n'.join(inp)+'\n',zeros


def allow_gamma(U):
    class V(U._View):
        def __init__(self,coordinates,anchors=(0,1),formal=True):
            self.coordinates=c=coordinates
            self.D=D=c.D
            X=c.entry
            a,b=anchors
            self.gamma=g=(X(0,a,a)+X(1,a,b)+X(2,b,a)+X(3,b,b))/3+(U._Form({-1:c.grid}) if formal else U._Form())
            self.a=[g-X(0,i,i) for i in range(D)];self.b=[X(3,i,i)-g for i in range(D)]
            total=-U._sum(self.a+self.b)/c.w;t=D-2
            h=X(3,D,D)-X(0,D,D)-total
            last=g-4*(t-1)*c.q-h/2-X(0,D,D)
            self.a.append(last);self.b.append(total-last);self._entries={}
            self.row_sums={b:tuple(U._sum(c.weight(k)*self.entry(b,i,k) for k in range(D+1)) for i in range(D+1)) for b in (0,3)}
            self.column_sums={b:tuple(U._sum(c.weight(k)*self.entry(b,k,i) for k in range(D+1)) for i in range(D+1)) for b in (0,3)}
    U._View=V

def run(lo,hi,formal=False):
    U=construct.read_lita(ROOT/'.local/ref/lita_odd.py',odd=True)
    def guard(N):assert N>=9 and N%2
    U._check_dimension=guard
    if formal:allow_gamma(U)
    print('range',lo,hi,'degree-bound-safe samples',hi-lo+1,flush=True);start=perf_counter();D=[]
    for d in range(lo,hi+1):
        M,zeros=setup(d,U,formal);z=subprocess.run([str(HERE/'E34_odd_orbit_coefficients.run')],input=M,text=True,capture_output=True,check=True)
        v=json.loads(z.stdout);v['empty_edges']=zeros;D.append(v);print(v,'elapsed',round(perf_counter()-start,1),flush=True)
        (HERE/f'E34-extended-odd-LITA-orbit-samples-d{lo}-{hi}{"-formal-gamma" if formal else ""}.json').write_text(json.dumps(D,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),len(sys.argv)>3 and sys.argv[3]=='formal')
