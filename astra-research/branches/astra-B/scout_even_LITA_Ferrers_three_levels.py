"""Target true staircase outer signatures directly, not random width perturbations."""
from pathlib import Path
from itertools import product
from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
import json,sys,time
from scout_even_LITA_shared_star_outer import rank_even,local,leaves,HERE,E,ROOT,read,check,support
from scout_even_LITA_Ferrers_outer import price,rectangle

def signatures(T,Q):
    n=len(T);O=[tuple(tuple(2 if i==h else 1 if i==m else 0 for i in range(q))for h in range(q)for m in range(q)if h!=m) if q>=3 else ((2,0),(0,2))for q in Q];C={}
    for C0 in product(*O):
        H=[];old=Counter();new=Counter();score=0
        for k,G in enumerate(T):
            v=tuple(min(max(C0[i][a]for a,b in G[i]),max(C0[i][b]for a,b in G[i-1]))for i in range(3));old[v]+=1
            if v!=(2,2,2):continue
            M=[]
            for i,V in enumerate(G):
                j=(i+1)%3;x=max(C0[j][b]for a,b in V if C0[i][a]==2);y=max(C0[j][b]for a,b in V if C0[i][a]>=1);
                M.append((x,y));score+=int((x,y)==(0,1) and 1 in C0[i] and 1 in C0[j]);
            new[tuple(M)]+=1
        if not score:continue
        key=(tuple(tuple(a.count(i)for i in range(3))for a in C0),tuple(sorted(old.items())),tuple(sorted(new.items())));C.setdefault(key,(C0,score));
    return sorted(((v[1],key,v[0])for key,v in C.items()),reverse=True)


@lru_cache(maxsize=60000)
def slot(d,B,M,i):
    n=2*d;j=(i+1)%3;a,b=B[i];u,v=B[j];lv=(v,u,0);x,y=M;W=(lv[x],)*a+(lv[y],)*(b-a);q=price(d,W);r=rectangle(d,W);return q[0],r,q

def run(nseed=20,profiles=30):
    start=time.monotonic();L=leaves();P=HERE/'B-EVEN-LITA-SHARED-STAR-MASK-FAST-cap96-outer5-sourcesALL.json';Y=json.loads(P.read_text());J=json.loads((HERE/'B-EVEN-LITA-SHARED-STAR-MASK-OUTER-cap96-cross2.json').read_text());base={tuple(x['sorted_shape']):x['rank']for x in J['results']};
    for X in Y['results']:
        h=tuple(X['sorted_shape']);base[h]=min(X['rank'],base.get(h,L[h]))
    extra=HERE/'B-EVEN-54x71x67-STAR-EXACT-INVENTORY.json'
    if extra.exists():
        for x in json.loads(extra.read_text()):base[tuple(sorted(x['shape']))]=x['new']
    S0={y['file']:tuple(y['shape'])for y in json.loads((HERE/'B-E35-OUTER-RECTANGULAR-MASKS-sources.json').read_text())};lib={r['file']:r for r in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if r.get('file')}
    pool=list(dict.fromkeys(x['outer']for x in Y['results']if x['outer'] in lib and sum(z>=3 for z in S0[x['outer']])>=2));pool=pool[:nseed];C={};tests=0;good=0;shape_n=0;true=0;R={}
    for f in pool:
        n0=tests;n1=good;n2=shape_n;t0=time.monotonic();Q=S0[f];Z=lib[f];A=tuple(tuple(tuple(F(str(v))for v in V)for V in W)for W in read(Q,Z));check(A,Q);T=support(A,Q);R[f]=T;K0=signatures(T,Q);shape_n+=len(K0)
        seen=set()
        for _,(cnt,old,new),C0 in K0[:profiles]:
            for d in range(4,96//(2*max(Q))+4):
                n=2*d;r0=rank_even(n);nfull=L[(n,n,n)];bounds=tuple(sorted({(1,2),(1,3),(1,max(2,d//2)),(2,max(3,d//2)),(2,d),(2,d+1),(max(1,d//3),d),(max(1,d//2),d+2),(max(1,d//3),min(n-1,d+d//2))}));
                for B in product(bounds,repeat=3):
                    cost2=0;cost3=0
                    sizes=tuple((n-b,n-a,n)for a,b in B);D=tuple(sum(v*u for v,u in zip(x,y,strict=True))for x,y in zip(cnt,sizes,strict=True));S=tuple(sorted(D));
                    if max(D)>96:continue
                    b0=sum(w*L[tuple(sorted(sizes[i][v[i]]for i in range(3)))]for v,w in old)
                    for M,c in new:
                        U=tuple(slot(d,B,M[i],i)for i in range(3));r=sum(x[1]for x in U);v0=sum(x[0]for x in U);cost2+=c*max(0,nfull-r0+r);cost3+=c*max(0,nfull-r0+v0)
                    r=b0-cost2;v=b0-max(cost2,cost3);tests+=1;good+=int(v<r)
                    rr=base.get(S,L[S]);J1=C.setdefault(S,[rr,rr,None]);
                    if r<J1[0]:J1[0]=r
                    if v<J1[1]:
                        J1[1]=v;W=tuple(tuple(sizes[i][c]for c in t)for i,t in enumerate(C0));J1[2]=dict(shape=D,outer=f,stencil_control=r,widths=W,n=n,from_ferrers=cost3>cost2)
        print(f,'signatures',shape_n-n2,'cases',tests-n0,'local true',good-n1,'seconds',round(time.monotonic()-t0,2),flush=True)
    W=[]
    for S,(a,b,q) in C.items():
        if b<a and q and q['from_ferrers']:W.append(dict(sorted_shape=S,old=a,rank=b,gain=a-b,**q))
    W.sort(key=lambda q:(-q['gain'],q['sorted_shape']));D=dict(source_count=len(pool),full_signatures=shape_n,sampled_signatures_per_source=profiles,cases=tests,local_ferrers_gains=good,shapes=len(C),strict=len(W),results=W,scope='matched full-closure and optimistic one-rectangle control on the same sampled true 3-level staircase signatures, plus prior wide two-level prices; E35 special incident prices may be stronger for non-even leaves, so all winners require strengthened local replay before claim',seconds=time.monotonic()-start)
    (HERE/f'B-EVEN-LITA-FERRERS-THREE-LEVELS-{nseed}-{profiles}.json').write_text(json.dumps(D,indent=2)+'\n');print({k:v if k!='results'else v[:8]for k,v in D.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 20,int(sys.argv[2])if len(sys.argv)>2 else 30)
