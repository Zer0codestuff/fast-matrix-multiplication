"""Deterministic product-sketch replay. Identical-neighborhood buckets are folded by exact multiplicity."""
from collections import Counter, defaultdict
from itertools import product
from random import Random
import json

ZERO=(0,0,0,0); ONE=(1,0,0,1)
def add(a,b):
    if isinstance(a,int): return a+b
    return tuple((x+y)%16 for x,y in zip(a,b))
def neg(a):
    if isinstance(a,int): return -a
    return tuple(-x%16 for x in a)
def mult(a,b):
    if isinstance(a,int): return a*b
    x,y,z,t=a;r,s,u,v=b
    return ((x*r+y*u)%16,(x*s+y*v)%16,(z*r+t*u)%16,(z*s+t*v)%16)
def summa(xs,z):
    for x in xs:z=add(z,x)
    return z
def matmul(a,b,z):
    return [[summa((mult(x,y) for x,y in zip(row,col)),z)
             for col in zip(*b)] for row in a]

class Graph:
    def __init__(self,n,groups):
        self.n=n; self.groups=[(frozenset(s),m) for s,m in groups]
        lists=[[] for x in range(n)]
        for b,(S,m) in enumerate(self.groups):
            for x in S:lists[x].append(b)
        self.adj=lists
        ds={sum(self.groups[b][1] for b in row) for row in lists}
        assert len(ds)==1
        self.degree=ds.pop()
        self.bits=max(1,(n-1).bit_length())

def shared_graph(n):
    return Graph(n,[([x],255) for x in range(n)]+[(range(n),1)])

def trap_graph():
    # 512 vertices, degree 512; expansion loss at most 2/512.
    # x=0 has no private bucket, its neighbors each shared with a different satellite.
    return Graph(512,[([x],510) for x in range(1,512)]
                     +[([0,x],1) for x in range(1,512)]+[(range(512),1)])

def sketch(C,L,R,z):
    ans={}
    for (x,y),v in C.items():
        assert v!=z
        for b in L.adj[x]:
            for c in R.adj[y]:
                d=ans.setdefault((b,c),[z]*(1+L.bits+R.bits))
                d[0]=add(d[0],v)
                for k in range(L.bits):
                    if x>>k&1:d[1+k]=add(d[1+k],v)
                for k in range(R.bits):
                    if y>>k&1:d[1+L.bits+k]=add(d[1+L.bits+k],v)
    return ans

def observation_via_dense_product(A,B,L,R,z,one):
    # Independent row matrices; unlike sketch(), actually multiply H*A*B*Q.
    H=[]; hid=[]
    Q_t=[]; qid=[]
    for b,(S,m) in enumerate(L.groups):
        for j in range(1+L.bits):
            hid.append((b,j))
            H.append([one if x in S and (j==0 or x>>(j-1)&1) else z for x in range(L.n)])
    for c,(S,m) in enumerate(R.groups):
        for j in range(1+R.bits):
            qid.append((c,j))
            Q_t.append([one if y in S and (j==0 or y>>(j-1)&1) else z for y in range(R.n)])
    product=matmul(matmul(H,A,z),matmul(B,list(zip(*Q_t)),z),z)
    out={}
    for i,(b,j) in enumerate(hid):
        for k,(c,l) in enumerate(qid):
            if j and l:continue
            u=j if j else (L.bits+l if l else 0)
            out.setdefault((b,c),[z]*(1+L.bits+R.bits))[u]=product[i][k]
    return {k:v for k,v in out.items() if any(a!=z for a in v)}

def combine(a,b,z,subtract=False):
    c=dict(a)
    for k,v in b.items():
        x=add(c.get(k,z),neg(v) if subtract else v)
        if x==z:c.pop(k,None)
        else:c[k]=x
    return c

def decoder(obs,L,R,z):
    D=L.degree*R.degree; vote=defaultdict(Counter)
    for (b,c),row in obs.items():
        s=row[0]
        if s==z or any(v not in (z,s) for v in row[1:]):continue
        x=sum(1<<j for j in range(L.bits) if row[1+j]==s)
        y=sum(1<<j for j in range(R.bits) if row[1+L.bits+j]==s)
        if x in L.groups[b][0] and y in R.groups[c][0]:
            vote[x,y][s]+=L.groups[b][1]*R.groups[c][1]
    out={}
    for k,tally in vote.items():
        assert sum(tally.values())<=D
        v,n=tally.most_common(1)[0]
        if 2*n>D:out[k]=v
    return out

def prune(C,rx,cy):
    rows=Counter();cols=Counter();out={}
    kept=[]
    for x,y in sorted(C):
        if rows[x]<rx:kept.append((x,y));rows[x]+=1
    for x,y in sorted(kept,key=lambda k:(k[1],k[0])):
        if cols[y]<cy:out[x,y]=C[x,y];cols[y]+=1
    return out

def check_support(E,L,R,T,require_heavy=False):
    s=len(E)
    row=Counter(x for x,y in E)
    assert max(row.values(),default=0)<=T
    load=[sum(row[x] for x in S) for S,m in L.groups]
    heavy=sum(a*m for a,(_,m) in zip(load,L.groups) if a>4*T)
    if require_heavy:assert heavy
    assert 3*256*heavy<=4*L.degree*s
    occupied={(b,c) for x,y in E for b in L.adj[x] for c in R.adj[y]}
    cells=sum(L.groups[b][1]*R.groups[c][1] for b,c in occupied)
    D=L.degree*R.degree
    assert 384*cells>=379*D*s
    return dict(s=s,heavy=heavy,collided_redundancy=D*s-cells)

def run(C,L,R,z,rx,cy,noise=None,require_heavy=False,obs_exact=None):
    assert max(Counter(x for x,y in C).values(),default=0)<=rx
    assert max(Counter(y for x,y in C).values(),default=0)<=cy
    D=L.degree*R.degree; A={}
    obs_exact=obs_exact if obs_exact is not None else sketch(C,L,R,z)
    noise={} if noise is None else noise
    f=sum(L.groups[b][1]*R.groups[c][1]*sum(x!=z for x in v) for (b,c),v in noise.items())
    T=max(1,2*rx)
    obs={k:list(obs_exact.get(k,[z]*(1+L.bits+R.bits))) for k in obs_exact.keys()|noise.keys()}
    for k,q in noise.items():obs[k]=[add(x,y) for x,y in zip(obs[k],q)]
    S=max(len(C),rx*rx,cy*cy,1)
    assert f*32<=D*S
    reports=[]
    for j in range((4*(S+1)).bit_length()):
        E=combine(C,A,z,subtract=True)
        assert max(Counter(y for x,y in E).values(),default=0)<=2*cy
        info=check_support(E,L,R,T,require_heavy and j==0)
        if not E and not f:break
        sub=sketch(A,L,R,z)
        res={k:[add(x,neg(y)) for x,y in zip(obs.get(k,[z]*(1+L.bits+R.bits)),
                                              sub.get(k,[z]*(1+L.bits+R.bits)))]
             for k in obs.keys()|sub.keys()}
        # Ensure using cached difference is at every step exactly residual sketch plus corruption.
        direct=sketch(E,L,R,z)
        for k in res.keys()|direct.keys()|noise.keys():
            d=direct.get(k,[z]*(1+L.bits+R.bits));q=noise.get(k,[z]*(1+L.bits+R.bits))
            assert res.get(k,[z]*(1+L.bits+R.bits))==[add(x,y) for x,y in zip(d,q)]
        F=decoder(res,L,R,z)
        err=len(combine(E,F,z,subtract=True)); s=len(E)
        assert 48*D*err<=5*D*s+192*f, (err,s,f,D)  # Eq. (4), theta=5/384
        A=prune(combine(A,F,z),rx,cy)
        err1=len(combine(C,A,z,subtract=True))
        assert 16*D*err1<=5*D*s+192*f
        reports.append(dict(**info,raw_error=err,after_prune=err1))
    final=len(combine(C,A,z,subtract=True))
    assert 44*D*final<11*D+768*f
    return dict(f=f,D=D,steps=reports,final=final)

def micro_noncomm():
    L=shared_graph(5);R=shared_graph(5)
    C={(0,3):(1,15,0,2),(1,0):(3,1,1,0),(2,0):(0,4,0,1),(3,2):(12,0,7,0),(4,1):(0,1,0,0)}
    A=[[ONE if i==j else ZERO for j in range(R.n)] for i in range(L.n)]
    B=[[C.get((i,j),ZERO) for j in range(R.n)] for i in range(L.n)]
    rng=Random(1703)
    for _ in range(21):
        i,j=rng.sample(range(5),2)
        r=tuple(rng.randrange(16) for _ in range(4))
        for x in range(5):A[x][j]=add(A[x][j],mult(A[x][i],r))
        for y in range(5):B[i][y]=add(B[i][y],neg(mult(r,B[j][y])))
    assert matmul(A,B,ZERO)==[[C.get((i,j),ZERO) for j in range(5)] for i in range(5)]
    obs=observation_via_dense_product(A,B,L,R,ZERO,ONE)
    assert obs=={k:v for k,v in sketch(C,L,R,ZERO).items() if any(z!=ZERO for z in v)}
    return run(C,L,R,ZERO,1,2,obs_exact=obs)

if __name__=="__main__":
    L=trap_graph(); R=shared_graph(4)
    C={(x,0):(1 if x==0 else -1) for x in range(L.n)}
    t=run(C,L,R,0,1,L.n,require_heavy=True)
    assert t["final"]==0 and [v["after_prune"] for v in t["steps"]]==[1,0]
    # One compressed representative fault, repeated across only 255 real cells.
    fake=[0]*(1+L.bits+R.bits);fake[0]=9
    for j in range(L.bits):
        if 7>>j&1:fake[1+j]=9
    for j in range(R.bits):
        if 2>>j&1:fake[1+L.bits+j]=9
    no=run(C,L,R,0,1,L.n,noise={(next(b for b,(xs,m) in enumerate(L.groups) if xs=={0,7}),2):fake},require_heavy=True)
    assert no["f"]*32<=no["D"] and not no["final"]
    # Larger adversarial error can create a strict fake majority; degree truncation and
    # analytic noise floor, not unconditional exactness, are then the promise.
    L2=shared_graph(4);R2=shared_graph(4)
    X={(0,1):5,(1,1):-3,(2,2):4,(3,3):-1}
    bad=[7]+[0]*(L2.bits+R2.bits)  # private cell (0,0), fake edge (0,0)
    # Pad the admissible S via cap 6 to make the large corruption legal in the theorem.
    big=run(X,L2,R2,0,6,6,noise={(0,0):bad})
    # This direct truncation fixture removes a true cell because a lower-index extra ties up its cap.
    assert prune({(0,0):7,(0,1):5},1,1)=={(0,0):7}
    m=micro_noncomm()
    assert not m["final"]
    print(json.dumps({"signed_trap":t,"small_adversarial_noise":no,"large_noise_floor":big,"noncommutative_cache":m}))
