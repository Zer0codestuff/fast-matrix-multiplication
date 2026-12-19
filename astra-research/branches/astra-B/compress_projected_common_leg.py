"""Exact rank compression of all common-factor cohorts in a projected FMMQ witness."""
from pathlib import Path
from collections import defaultdict,Counter
from fractions import Fraction as F
import gzip,sys,json,time,hashlib
from install_E51_column_aggregate import load,read,normalize,norm,write
HERE=Path(__file__).resolve().parent

def add(R,S,k):
 if not k:return
 for i,c in S.items():
    z=R.get(i,0)+k*c
    if z:R[i]=z
    else:R.pop(i,None)

def coords(L):
 B=[];D={};C=[]
 for W in L:
    G=dict(W);z={}
    for i,(V,R)in sorted(D.items()):
        c=G.get(i,0)
        if c:add(G,V,-c);add(z,R,c)
    if G:
        i=min(G);h=F(G[i]);new=len(B);B.append(W)
        v={j:F(a,h)for j,a in G.items()};r={j:-F(a,h)for j,a in z.items()};r[new]=1/h;D[i]=(v,r)
        C.append({new:F(1)})
    else:C.append(z)
 return B,C

def one(G,leg):
 n=len(G);q=(leg+1)%3;r=(leg+2)%3;common=G[0][1][leg];assert all(V[leg]==common for _,V in G)
 def transpose_and_compose(U,q,r):
    B,C=coords([V[q]for _,V in U]);Z=[{}for _ in B]
    for (w,V),A in zip(U,C,strict=True):
        Q=dict(V[r]);
        for j,c in A.items():add(Z[j],Q,w*c)
    T=[]
    for V,S in zip(B,Z,strict=True):
        h,Y=normalize(S)
        if not h:continue
        G=[None]*3;G[leg]=common;G[q]=V;G[r]=tuple(Y);T.append((h,tuple(G)))
    return T
 T=transpose_and_compose(G,q,r)
 if len(T)==n:
    T=transpose_and_compose(G,r,q)
 if len(T)<n:T=transpose_and_compose(T,r,q)
 if len(T)==n:return None
 # Full dyad coefficient comparison, entirely independent of exact row reduction.
 A={};Y={}
 for U,W in ((G,A),(T,Y)):
    for w,V in U:
        for i,x in V[q]:
            for j,y in V[r]:W[i,j]=W.get((i,j),0)+w*x*y
 assert {q:z for q,z in A.items()if z}=={q:z for q,z in Y.items()if z}
 return T

def run(filename,rounds=3):
 t0=time.monotonic();p=Path(filename)
 with gzip.open(p,'rt')as f:S,n=load(f);U=list(map(read,f));assert len(U)==n
 changes=[];stats=[]
 for trial in range(rounds):
    before=len(U)
    for leg in range(3):
        H=defaultdict(list)
        for i,(w,W)in enumerate(U):
            a,f=norm(W[leg]);V=list(W);V[leg]=a;H[a].append((i,(w*f,tuple(V))))
        P={};keep=set();N=[];s0=Counter();stat=dict(round=trial,leg=leg,attempts=0,matched_products=0,biggest=0)
        for G in H.values():
            if len(G)<2:continue
            stat['attempts']+=1;stat['matched_products']+=len(G);stat['biggest']=max(stat['biggest'],len(G))
            V=one([r for _,r in G],leg)
            if V is None:continue
            old=[i for i,y in G];P[old[0]]=V;keep.update(old);s0[len(G),len(V)]+=1
        for i,t in enumerate(U):
            if i not in keep:N.append(t)
            elif i in P:N.extend(P[i])
        stat.update(rank_before=len(U),rank_after=len(N),merged_classes=[[a,b,c]for (a,b),c in sorted(s0.items())]);stats.append(stat);U=N
        if stat['rank_before']!=stat['rank_after']:changes.append(stat)
    if len(U)==before:break
 r=len(U);X=dict(source=p.name,shape=S,original=n,rank=r,stats=stats,successes=changes,seconds=time.monotonic()-t0,scope='complete exact common-single-leg cohort rank compression for up to named cyclic passes; fixed tensor projection, not full rank optimization')
 if n>r:
    h=hashlib.sha256();f=HERE/('x'.join(map(str,S))+f'_m{r}_Q_B-compressed-common-leg-from{n}.txt.gz');X['archive']=f.name
    with gzip.GzipFile(filename=str(f),mode='wb',mtime=0,compresslevel=3)as z:
        def put(q):h.update(q);z.write(q)
        class Sink:
            def write(self,q):put(q)
        put(f'FMMQ1 {" ".join(map(str,S))} {r}\n'.encode())
        for w,G in U:write(Sink(),w,G)
    X['sha256_uncompressed']=h.hexdigest()
 (HERE/(p.name.removesuffix('.txt.gz')+'-common-leg-exact-compression.json')).write_text(json.dumps(X,indent=2)+'\n');print({k:v if k!='stats'else v[:3]for k,v in X.items()},flush=True)
if __name__=='__main__':
 for f in sys.argv[1:]:run(f)
