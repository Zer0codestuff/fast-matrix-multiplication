"""Shared Q(m) edge palette for any subset of the six physical E32 anchors."""
from collections import Counter,defaultdict
from itertools import combinations, permutations,product
from math import comb
from functools import lru_cache as memo
import json,sys,time
from scout_E33_coherent_anchors import HERE,backend,ar
from five_cut_symbolic import K,zero,one,vs
from certify_e20_boundary_completion import key_coords

def shapes():
    G=tuple(range(6))
    for k in (0,1,2,3):
        for U in combinations(G,k):
            yield k,U,U+tuple(range(6,9-k))

def check(p,anchors,eqs):
    B={};stat=[]
    for U,rows in eqs:
        if not set(U).issubset(anchors):continue
        k=0;bads=0;good=0
        for q,w,loc in rows:
            r=dict(q);b=w
            while r:
                i=min(r);a=r.pop(i)
                if i not in B:
                    B[i]=({j:v/a for j,v in r.items()},b/a);good+=1;break
                a0,b0=B[i];b-=a*b0
                for j,v in a0.items():
                    y=r.get(j,zero)-a*v
                    if y:r[j]=y
                    else:r.pop(j,None)
            else:
                if b:
                    if not bads:example=(loc,str(w),str(b))
                    bads+=1
            k+=1
        stat.append((U,k,good,bads,None if bads==0 else example))
    X={}
    for i,(q,w) in sorted(B.items(),reverse=True):
        x=w-sum((v*X.get(j,zero) for j,v in q.items()),zero)
        if x:X[i]=x
    # Replay every equation independently in this explicit gauge, record
    # conflicting term orbits, then ship the common face if it is exact.
    missed={};bad_count=0;checks=0
    for U,R in eqs:
        if not set(U).issubset(anchors):continue
        for q,w,loc in R:
            u,v,t=loc;z=w-sum((a*X.get(i,zero) for i,a in q),zero);checks+=1
            if z:
                k,tup,j=t;T=(k,tup,j)
                if T not in missed:missed[T]=(str(z),u,v)
                bad_count+=1
    return dict(phase=p,anchors=anchors,coefficient_equations=checks,replay_bad_count=bad_count,pivots=len(B),nonzero_variables=len(X),
                bad_terms=[(T,-1 if 6 in T[1] else 0,V) for T,V in missed.items()],
                intended_gauge=[[i,str(x)] for i,x in sorted(X.items())],group_ledger=stat)

def main():
    start=time.monotonic();target,raw,y,C0,tail=backend();subsets=[tuple(int(s) for s in w) for w in sys.argv[1:]] or [(0,1,2,3,4,5)]
    profiles=defaultdict(list)
    for p in (0,1,2):
        E=[]
        for k,U,I in shapes():
            if not any(set(U).issubset(S) for S in subsets):continue
            if not k:continue
            W=[('triangle',q,j) for q in permutations(I) for j in (0,3)]+[('triangle_cube',q,j) for q in ((I[0],I[1],I[2]),(I[0],I[2],I[1])) for j in (0,3)]
            dist=tuple(range(6,11-k));u0=[u for u in C0[p] if u[1]<6 or u[1] in dist];v0=[v for v in C0[(p+1)%3] if v[1]<6 or v[1] in dist];rows=[]
            for T in W:
                A=ar(T,p)
                def key(c,a,b,u,v):
                    a0,b0,u0,v0=key_coords((0,a),(0,b),u,v)
                    return c,a0[1],b0[1],u0,v0
                for u,v in product(u0,v0):
                    q=[];w=target(p,T,u,v)
                    for c,a,b,s in A:
                        if a>=6 and b>=6:
                            w-=s*y(p,c,a,b,u,v);continue
                        w-=s*raw(p,('bulk_y',(a,b),c),u,v)
                        q.append((key(c,a,b,u,v),s*one))
                    rows.append((tuple(q),w,(u,v,T)))
            E.append((U,rows))
        print('assembled',p,sum(len(rows) for _,rows in E),round(time.monotonic()-start,1),flush=True)
        for S in subsets:
            out=check(p,S,[t for t in E if len(t[0])<3]);profiles[S].append(out)
            extra=check(p,S,E);profiles[S].append(extra)
            print('profile',p,S,[(r['pivots'],r['nonzero_variables'],r['replay_bad_count'],len(r['bad_terms'])) for r in (out,extra)],round(time.monotonic()-start,1),flush=True)
            (HERE/('E33-E32-MULTI-ANCHOR-QM-A'+''.join(map(str,S))+'.json')).write_text(json.dumps(profiles[S],indent=2)+'\n')
if __name__=='__main__':main()
