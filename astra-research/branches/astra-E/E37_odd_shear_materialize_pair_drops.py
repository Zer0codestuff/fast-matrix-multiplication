"""Expand exact pair relations by symmetry and eliminate all pivots."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
from itertools import product
from time import perf_counter
from math import lcm
import sys,json,gzip,hashlib
from merge_weighted_pairs_exact import load,read,normalize
p=Path(__file__).resolve().parent
def run(path,relations):
 t0=perf_counter();tags0=json.load(open(str(path).removesuffix('.txt.gz')+'-tags.json'));tags=[(k,tuple(v),r) for k,v,r in tags0]
 with gzip.open(path,'rt') as f:
    S,n=load(f);S=list(map(int,S));T=[read(L) for L in f]
 assert len(tags)==n;d=(S[2]-1)//2
 def ts(a):return (a[0], min(a[1][k:]+a[1][:k] for k in range(3)) if a[0]=='cube' else a[1],a[2])
 idx={ts(k):j for j,k in enumerate(tags)};assert len(idx)==n
 J=json.load(open(relations));R={q['modular_support']:{i:F(v) for i,v in q['expanded']} for q in J}
 def trans(a,b,j,t):
    n,m=S[j],S[(j+1)%3];i,k=divmod(t,m)
    def swap(i,w):
        i+=int(w==2*d-1 and i>=d+3);r,s=divmod(i,d)
        v=r*d+(b if s==a else a if s==b else s)
        return v-int(w==2*d-1 and v>d+3)
    return swap(i,n)*m+swap(k,m)
 def give(R,a,b):
    if a==b:return dict(R)
    V={}
    for i,c in R.items():
        h,u,v=tags[i];j=idx[ts((h,tuple(b if k==a else a if k==b else k for k in u),v))];sg=1
        for g in (1,2):
            A=tuple(sorted((trans(a,b,g,k),z) for k,z in T[i][1][g]));B=T[j][1][g]
            if A==B:continue
            assert tuple((k,-z) for k,z in A)==B,(a,b,j,g,tags[i],tags[j]);sg=-sg
        assert j not in V;V[j]=sg*c
    return V
 def exact(R):
    Z=defaultdict(int);D=lcm(*(c.denominator for c in R.values()))
    for i,a in R.items():
        c=int(a*D)
        for (u,w),(v,z) in product(*T[i][1][1:]):Z[u*S[0]*S[2]+v]+=c*w*z
    assert not any(Z.values())
    return len(Z)
 V=[R[k] for k in (0,1,2,3) if k in R];j0=next(q['source_tag'][1][0] for q in J if q['modular_support']==4)
 for j in range(4,d-1):V.append(give(R[4],j0,j))
 pivots0=[idx['vert',(j,),5] for j in (1,d-1,*range(4,d-1))]
 P={};cert=[]
 for Q in V:
    cert.append(exact(Q));K=dict(Q)
    for i,R0 in P.items():
        v=K.get(i,F(0))
        if v:
            for j,c in R0.items():
                z=K.get(j,F(0))-v*c
                if z:K[j]=z
                else:K.pop(j,None)
    if K:
        i=next((k for k in pivots0 if k in K),min(K));v=K[i];P[i]={k:z/v for k,z in K.items()}
 for i,R0 in list(P.items())[::-1]:
    A=tuple(P)
    for j in A[:A.index(i)]:
        Q=P[j];z=Q.get(i,F(0))
        if z:
            for k,c in R0.items():
                w=Q.get(k,F(0))-z*c
                if w:Q[k]=w
                else:Q.pop(k,None)
 assert all(len(set(Q)&set(P))==1 for i,Q in P.items());print('exact relations',len(cert),'independent',len(P),'pivots',[tags[i] for i in P],'total exact rows',sum(cert),flush=True)
 M=defaultdict(dict)
 for i,R0 in P.items():
    u=T[i][0]
    for j,c in R0.items():
        if j==i:continue
        M[j][i]=-u*c
 ans=[];taglist=[]
 for i,(w,V) in enumerate(T):
    if i in P:continue
    V=list(V)
    if i in M:
        R0=defaultdict(F,{j:w*c for j,c in V[0]})
        for j,c in M[i].items():
            for k,z in T[j][1][0]:R0[k]+=c*z
        w,V[0]=normalize({j:c for j,c in R0.items() if c})
        if not V[0]:continue
    ans.append((w,V));taglist.append(tags[i])
 dest=p/('x'.join(map(str,S))+f'_m{len(ans)}_Q_odd_LITA_E37-shear-pairs.txt.gz');h=hashlib.sha256()
 with gzip.GzipFile(filename=str(dest),mode='wb',mtime=0,compresslevel=5) as f:
    def put(b):f.write(b);h.update(b)
    put(('FMMQ1 '+' '.join(map(str,(*S,len(ans))))+'\n').encode())
    for w,V in ans:
        U=[w.numerator,w.denominator]
        for Q in V:U.extend([len(Q),*(c for s in Q for c in s)])
        put((' '.join(map(str,U))+'\n').encode())
 out=dict(artifact=dest.name,rank=len(ans),total_exact_pair_rows=sum(cert),sha256_uncompressed=h.hexdigest(),pivots=[tags[i] for i in P],old_rank=n,seconds=perf_counter()-t0)
 (p/(dest.name.removesuffix('.txt.gz')+'-tags.json')).write_text(json.dumps(taglist)+'\n')
 (p/(dest.name.removesuffix('.txt.gz')+'-recipe.json')).write_text(json.dumps(dict(**out,relations=[dict(pivot=i,items=[[j,str(z)] for j,z in Q.items()]) for i,Q in P.items()]),indent=2)+'\n')
 print(out,flush=True)
if __name__=='__main__':run(Path(sys.argv[1]),Path(sys.argv[2]))
