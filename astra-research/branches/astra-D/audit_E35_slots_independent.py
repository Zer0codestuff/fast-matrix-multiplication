"""Independent tag/slot and first-column functional audit for E35 (uniform proof in D note)."""
from fractions import Fraction as Q
import hashlib,importlib.util,json
from pathlib import Path
from itertools import combinations, permutations
from collections import defaultdict
D=Path(__file__).parent
P=D/'../../../.local/ref/lita_odd.py'
digest=hashlib.sha256(P.read_bytes()).hexdigest()
assert digest=='674f39fdfa4c39d07de53e42f720798ffc09d4ea4c44a0efd90f10eaf0567418'
S=importlib.util.spec_from_file_location('d_odd_source',P)
U=importlib.util.module_from_spec(S);S.loader.exec_module(U)
U._check_dimension=lambda n:None

def slotdict(N):
    d=N//2
    ctx=U._Coordinates(N);views=(U._View(ctx),)*3
    K={};groups={
        'edge':(U._edge_terms,[(v,s)for x,y in combinations(range(d),2)for v in ((x,y),(y,x))for s in range(12)]),
        'boundary':(U._boundary_terms,[((x,),s)for x in range(d)for s in range(28)]),
        'column':(U._column_correction_terms,[((i,j),s)for i in range(d+1)for j in range(d+1)if i!=j for s in range(6)]),
        }
    for k,(g,T)in groups.items():
        for (u,s),w in zip(T,g(ctx,views),strict=True):K[k,u,s]=w
    k=('cube',(0,1,d),0);w=tuple(v*((2-d)if h==2 else 1)for h,v in enumerate(U._cycle(q,0,1,d,0)for q in views))
    K[k]=w
    return K

def vector(g,N,e):
    V=[0]*N
    for pos,c in g.items():
        i,j=divmod(pos,N);V[i]+=c*e[j]
    return V
def scalar(g,w):
    a=next(j for j,x in enumerate(w) if x)
    q=Q(g[a],w[a]);assert q and all(x==q*y for x,y in zip(g,w))
    return q
def test(d):
    N=2*d+1;t=d-2;w=-t;K=slotdict(N);e=[1]*N;e[d]=w
    def s(j):
        a=[0]*N;a[j]=a[d+1+j]=1;return a
    S=[s(j)for j in range(d)];H=[sum(t[i]for t in S)for i in range(N)]
    B=H[:];B[d]+=w
    L=[(('edge',(0,j),1),S[j])for j in range(1,d-1)]+[(('edge',(0,1),2),S[0]),(('boundary',(0,),16),H),(('cube',(0,1,d),0),B)]
    first=[]
    for a,v in L:
        q=scalar(vector(K[a][2],N,e),v)
        first.append([a,str(q)])
    col_exact=(('boundary',(i,),18)for i in range(d))
    X=list(col_exact)+[('column',(d,j),1)for j in range(d)]
    for tag in X:
        F=K[tag][2]
        assert F and all(j%N==d for j in F)
    Arow={('column',(i,j),s)for i in range(d+1)for j in range(d+1)if i!=j for s in (0,3)}
    Brow={('column',(i,j),s)for i in range(d+1)for j in range(d+1)if i!=j for s in (2,5)}
    for tags,ax in ((Arow,0),(Brow,1)):
        for tag in tags:
            cols=defaultdict(dict)
            for x,v in K[tag][ax].items():
                i,j=divmod(x,N);cols[j][i]=v
            for u in cols.values():scalar([u.get(i,0)for i in range(N)],e)
    assert len(Arow)==len(Brow)==2*d*(d+1) and not Arow&Brow and not Arow&set(X)
    C1={z for z,_ in L}|{('column',(0,j),5)for j in [*range(1,d-1),d]}|{('edge',(0,d-1),4)}
    C2={('edge',(0,j),0)for j in range(1,d-1)}|{('edge',(0,1),1),('boundary',(0,),15),('edge',(0,d-1),3)}|{('column',(0,j),4)for j in [*range(1,d-1),d]}
    assert len(C1)==2*d+1 and len(C2)==2*d and all(all(K[z])for z in C1|C2|Arow|Brow|set(X))
    assert C1&C2=={('edge',(0,1),1)}
    assert C1&Brow=={('column',(0,j),5)for j in [*range(1,d-1),d]}
    assert not C1&Arow and not C2&(Arow|Brow)
    assert len(C1|C2|Arow|Brow)==4*d*(d+1)+3*d+1
    return dict(d=d,raw_dual_scales=first,literal_one=len(X)+len(Arow),complete_one=len(Arow|C1),complete_two=len(C1|C2|Arow|Brow),shared_slot=sorted(C1&C2))
if __name__=='__main__':
    LOG=[]
    for d in (4,5,8,16,23):
       z=test(d);LOG.append(z);print(d,z['literal_one'],z['complete_one'],z['complete_two'],flush=True)
    (D/'audit_E35_slots_independent_result.json').write_text(json.dumps(dict(source_sha=digest,replay=LOG),indent=2)+'\n')
