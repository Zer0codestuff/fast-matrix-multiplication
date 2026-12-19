"""Close exact pair dependencies under ordinary permutations and eliminate a simultaneous basis."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict,deque
from functools import lru_cache as memo
from itertools import product
from time import perf_counter
from math import lcm
import sys,json,gzip,hashlib
from merge_weighted_pairs_exact import load,read,normalize
p=Path(__file__).resolve().parent
P=10000019
def run(path,relations,cut,close,mode):
 t0=perf_counter();tag0=json.load(open(str(path).removesuffix('.txt.gz')+'-tags.json'));tags=[(k,tuple(v),r) for k,v,r in tag0]
 with gzip.open(path,'rt') as f:
    S,n=load(f);S=list(map(int,S));T=[read(L) for L in f]
 assert len(tags)==n;d=(S[2]-1)//2;removed={d+j for j in cut};act=[list(range(a)) if a!=2*d-len(cut) else [i for i in range(2*d) if i not in removed] for a in S];rev=[{i:j for j,i in enumerate(r)} for r in act]
 def tk(a):return (a[0], min(a[1][k:]+a[1][:k] for k in range(3)) if a[0]=='cube' else a[1],a[2])
 ix={tk(k):j for j,k in enumerate(tags)};assert len(ix)==n
 legs=((mode+1)%3,(mode+2)%3);side=S[legs[1]]*S[(legs[1]+1)%3];J=json.load(open(relations));bases={};rex=[];orig=[]
 def modular(a):return a.numerator*pow(a.denominator,-1,P)%P
 def add(R):
    Q={i:modular(c) for i,c in R.items() if modular(c)}
    while Q:
        i=min(Q);v=Q[i];B=bases.get(i)
        if B is None:
            v=pow(v,-1,P);bases[i]={j:c*v%P for j,c in Q.items()};rex.append(R);return i
        for j,c in B.items():
            w=(Q.get(j,0)-v*c)%P
            if w:Q[j]=w
            else:Q.pop(j,None)
    return None
 def dot(R):
    Q=defaultdict(int);D=lcm(*(c.denominator for c in R.values()))
    for i,c in R.items():
        w=int(c*D);X=T[i][1]
        for (u,a),(v,b) in product(X[legs[0]],X[legs[1]]):Q[u*side+v]+=w*a*b
    assert not any(Q.values())
    return len(Q)
 for V in J:
    R={i:F(c) for i,c in V['expanded']};orig.append(dot(R));add(R)
 print('exact input vectors',len(orig),'independent',len(rex),'rows',sum(orig),'elapsed',round(perf_counter()-t0,1),flush=True)
 V=[j for j in range(4,d-1) if j not in cut];trans=list(zip(V,V[1:]))
 @memo(32768)
 def orient(i,a,b):
    h,W,r=tags[i];j=ix[tk((h,tuple(b if l==a else a if l==b else l for l in W),r))];sg=1
    def move(l):
        x,y=divmod(l,d);return x*d+(b if y==a else a if y==b else y)
    for k in legs:
        ku,kv=k,(k+1)%3;Y=[]
        for r,v in T[i][1][k]:
            x,y=divmod(r,S[kv]);x=rev[ku][move(act[ku][x])];y=rev[kv][move(act[kv][y])];Y.append((x*S[kv]+y,v))
        U=tuple(sorted(Y));V=T[j][1][k]
        if U==V:continue
        assert tuple((r,-c) for r,c in U)==V,(tags[i],tags[j],a,b,k)
        sg=-sg
    return j,sg
 if close:
    for t,R in enumerate(rex):
        for a,b in trans:
            H={j:sg*c for i,c in R.items() for j,sg in [orient(i,a,b)]}
            assert len(H)==len(R);last=add(H)
            if last is not None and (len(rex)<50 or len(rex)%10==0):print('closure dimension',len(rex),'steps',t,'sec',round(perf_counter()-t0,1),flush=True)
    print('full generated span',len(rex),flush=True)
 Q={}
 for R in rex:
    U=dict(R)
    for j,H in Q.items():
        c=U.get(j,F(0))
        if c:
            for i,v in H.items():
                z=U.get(i,F(0))-c*v
                if z:U[i]=z
                else:U.pop(i,None)
    assert U
    j=min(U);a=U[j];Q[j]={i:v/a for i,v in U.items()}
 L=list(Q)
 for k,i in reversed(list(enumerate(L))):
    A=Q[i]
    for j in L[:k]:
        B=Q[j];c=B.get(i,F(0))
        if c:
            for h,v in A.items():
                z=B.get(h,F(0))-c*v
                if z:B[h]=z
                else:B.pop(h,None)
 assert all(len(set(R)&set(L))==1 for R in Q.values())
 M=defaultdict(dict)
 for i,R in Q.items():
    u=T[i][0]
    for j,c in R.items():
        if j!=i:M[j][i]=-u*c
 ans=[];taglist=[]
 for i,(w,V) in enumerate(T):
    if i in Q:continue
    V=list(V)
    if i in M:
        R=defaultdict(F,{j:w*c for j,c in V[mode]})
        for j,c in M[i].items():
            for k,z in T[j][1][mode]:R[k]+=c*z
        w,V[mode]=normalize({j:c for j,c in R.items() if c})
        if not V[mode]:continue
    ans.append((w,V));taglist.append(tags[i])
 dest=p/('x'.join(map(str,S))+f'_m{len(ans)}_Q_odd_LITA_E39-{"orbit" if close else "local"}-pair-drops-mode{mode}.txt.gz');h=hashlib.sha256()
 with gzip.GzipFile(filename=str(dest),mode='wb',mtime=0,compresslevel=5) as f:
    def put(b):f.write(b);h.update(b)
    put(('FMMQ1 '+' '.join(map(str,(*S,len(ans))))+'\n').encode())
    for w,V in ans:
        U=[w.numerator,w.denominator]
        for W in V:U.extend([len(W),*(c for s in W for c in s)])
        put((' '.join(map(str,U))+'\n').encode())
 out=dict(artifact=dest.name,rank=len(ans),exact_input_pair_rows=sum(orig),sha256_uncompressed=h.hexdigest(),pivots=[tags[i] for i in L],old_rank=n,seconds=perf_counter()-t0,cut=cut)
 (p/(dest.name.removesuffix('.txt.gz')+'-tags.json')).write_text(json.dumps(taglist)+'\n')
 (p/(dest.name.removesuffix('.txt.gz')+'-recipe.json')).write_text(json.dumps(dict(**out,relations=[dict(pivot=i,items=[[j,str(z)] for j,z in R.items()]) for i,R in Q.items()]),indent=2)+'\n')
 print(out,flush=True)
if __name__=='__main__':run(Path(sys.argv[1]),Path(sys.argv[2]),tuple(map(int,sys.argv[3].split(','))),'--close' in sys.argv,int(sys.argv[4]))
