"""Search exact F2 trades in pairs of physically gauge-transformed decompositions."""
from pathlib import Path
from itertools import product, permutations,combinations
from functools import lru_cache
from collections import Counter,defaultdict
import json, argparse, time, random
from fmm_a293_full_fixed_axis_binary_factor_fiber import bits,flat
from fmm_a288_independent_binary_pair_fiber_audit import inds

def transform(T,n,move):
 k,p,q=move;j=(k+2)%3;d=n[(k+1)%3];m=n[k];b=n[j];mask=(1<<d)-1;R=[]
 for U in T:
    x=list(U);x[k]^=((x[k]>>(q*d))&mask)<<(p*d);x[j]^=sum((1<<(i*m+q))for i in range(b)if x[j]>>(i*m+p)&1);R.append(tuple(x))
 return R

def comp(T,U,vec,limit=15):
 A=set(T);B=set(U);X=sorted(A-B);Y=sorted(B-A);d=len(X);J={};N=[];Z=X+Y;n=len(Z);F=list(range(n));
 def root(z):
    while F[z]!=z:F[z]=F[F[z]];z=F[z]
    return z
 for i,t in enumerate(Z):
    x=vec(t);q=1<<i
    while x:
       j=x.bit_length()-1
       e=J.get(j)
       if e is None:J[j]=(x,q);break
       y,u=e;x^=y;q^=u
    if not x:
       N.append(q);I=list(inds(q));h=root(I[0]);
       for i0 in I[1:]:F[root(i0)]=h
 C=defaultdict(list);K=defaultdict(list)
 for i in range(n):C[root(i)].append(i)
 for q in N:K[root((q&-q).bit_length()-1)].append(q)
 H=(1<<d)-1
 def wt(z):return 2*(z&H).bit_count()-z.bit_count()
 def dense(q):return [Z[i]for i in inds(q&H)],[Z[i]for i in inds(q&~H)]
 C0=sorted([(len(V),len(K[k]),sum(i<d for i in V))for k,V in C.items()]);
 deduced=0
 for k,L in C.items():
    q=sum(1<<i for i in L)
    if wt(q)>0:return dense(q),C0,len(N),d
    for e in K[k]:
       if wt(e)>0:return dense(e),C0,len(N),d
    V=K[k];
    if 1<len(V)<=limit:
       q=0
       for i in range(1,1<<len(V)):
          q^=V[(i&-i).bit_length()-1];deduced+=1
          if wt(q)>0:return dense(q),C0,len(N),d
 return None,C0,len(N),d

def main():
 p=argparse.ArgumentParser();p.add_argument('out',type=Path);p.add_argument('schemes',nargs='+',type=Path);p.add_argument('--seconds',type=int,default=80);p.add_argument('--depth2',type=int,default=400);a=p.parse_args();R=[];Z=[json.loads(f.read_bytes())for f in a.schemes];n=Z[0]['n'];m=Z[0]['m'];assert all(w['n']==n and w['m']==m for w in Z);T=[[tuple(bits(v)for v in t)for t in zip(*(z[k]for k in 'uvw'))]for z in Z];assert all(len(set(t))==m for t in T);dims=[n[i]*n[(i+1)%3]for i in range(3)];start=time.monotonic();
 @lru_cache(maxsize=2400)
 def pair(v,w):return flat(v,w,dims[2]);
 @lru_cache(maxsize=2000)
 def vec(t):
    u,v,w=t;h=pair(v,w);return sum(h<<(j*dims[1]*dims[2])for j in inds(u))
 M=[(k,i,j)for k,d in enumerate(n)for i,j in permutations(range(d),2)];rng=random.Random(277342);cases=[(i,j,())for i,j in product(range(len(T)),repeat=2)];cases+= [(i,j,(q,))for q in M for i,j in product(range(len(T)),repeat=2)];cases+= [(i,j,tuple(rng.sample(M,2)))for i,j in (tuple(rng.randrange(len(T))for k in range(2))for r in range(a.depth2))];
 stat=Counter();Y=None;E=[]
 for it,(i,j,Q)in enumerate(cases):
    if time.monotonic()-start>a.seconds:break
    S=T[j];
    for q in Q:S=transform(S,n,q)
    win,cs,ns,d=comp(T[i],S,vec);stat[(len(Q),i,j)]+=1
    if it%100==0:print(dict(i=it,depth=len(Q),diff=d,nullity=ns,classes=len(cs),elapsed=time.monotonic()-start),flush=True)
    E.append(dict(reference=i,variant=j,operations=Q,support_difference=d,dependencies=ns,components=cs))
    if win:
       P,Q0=win;B0=sorted((set(T[i])-set(P))|set(Q0));assert len(B0)<m;
       f=a.out.with_name(a.out.stem+'-BINARY-RANK312.json');N={k:[[t[s]>>j&1 for j in range(dims[s])]for t in B0]for s,k in enumerate('uvw')};
       q0=0
       for v in P+Q0:q0^=vec(v)
       assert not q0
       with f.open('x')as q:json.dump(dict(n=n,m=len(B0),**N),q,separators=(',',':'));q.write('\n')
       Y=dict(rank=len(B0),file=str(f),removed=[list(t)for t in P],inserted=[list(t)for t in Q0],coordinates=Q,reference=i,variant=j);break
 with a.out.open('x') as q:json.dump(dict(sources=list(map(str,a.schemes)),cases=E,planned=len(cases),found=Y,scope='One-shear physical F2 gauge comparisons and bounded random two-shear samples. Tensor matroid computations are exact. Each component is examined for imbalanced full swap, individual null relations and all combinations of basis relations when nullity<=15; larger components may be incompletely searched.'),q,separators=(',',':'));q.write('\n')
 print(dict(cases=len(E),found=Y,elapsed=time.monotonic()-start),flush=True)
if __name__=='__main__':main()
