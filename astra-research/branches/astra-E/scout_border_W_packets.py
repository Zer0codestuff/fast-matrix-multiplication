"""Find three-product W state packets, with and without one exact flip."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from functools import lru_cache as memo
from itertools import permutations
import gzip,json,sys
from pathlib import Path
from time import perf_counter
from merge_weighted_pairs_exact import load,read,norm
HERE=Path(__file__).resolve().parent

def run(name):
    t0=perf_counter();M=[{} for _ in range(3)];U=[[] for _ in range(3)];G=[defaultdict(list) for _ in range(3)];L=[];weights=[]
    with gzip.open(name,'rt') as s:
        shape,n=load(s)
        for k,r in enumerate(s):
            w,V=read(r);E=[]
            for j,f in enumerate(V):
                v,m=norm(f);w*=m
                i=M[j].get(v)
                if i is None:i=len(U[j]);M[j][v]=i;U[j].append(v)
                E.append(i);G[j][i].append(k)
            L.append(tuple(E));weights.append(w)
    assert len(L)==n
    for g in M:g.clear()
    adjacency=[{k:set(a) for k,a in B.items() if len(a)>1} for B in G]
    direct=set()
    for i,(a,b,c) in enumerate(L):
        for j in adjacency[0].get(a,()):
            if i==j:continue
            for k in adjacency[1].get(b,set())&adjacency[2].get(L[j][2],set()):
                if k not in (i,j):direct.add(tuple(sorted((i,j,k))))
    print('direct W packets',len(direct),'time',round(perf_counter()-t0,1),flush=True)
    @memo(60000)
    def span(f,a,b,c):
        if a==b or c in (a,b):return
        X,Y,Z=[dict(U[f][i]) for i in (a,b,c)];I=X.keys()|Y.keys()
        if not Z.keys()<=I:return
        i=min(I);u,v=X.get(i,0),Y.get(i,0)
        for j in I:
            x,y=X.get(j,0),Y.get(j,0);d=u*y-v*x
            if d:break
        else:return
        A,B=Z.get(i,0),Z.get(j,0);e,f0=y*A-v*B,u*B-x*A
        if not(e and f0):return
        if all(e*X.get(i,0)+f0*Y.get(i,0)==d*Z.get(i,0) for i in I):return F(f0,e)
    PS=[];PT=[];N0=N1=0
    for s,t,r in permutations(range(3)):
        for Z in adjacency[s].values():
            for i,j in permutations(Z,2):
                if L[i][t]==L[j][t] or L[i][r]==L[j][r]:continue
                # Both flipped terms occur in the new W packet.
                # If only i is used, its changed t meets k, while i and l
                # share one unchanged mode and k and l share the other.
                for x,y in ((s,r),(r,s)):
                    for l in adjacency[x].get(L[i][x],()):
                        if l in (i,j):continue
                        for k in adjacency[y].get(L[l][y],()):
                            if k in (i,j,l):continue
                            N1+=1;q=span(t,L[i][t],L[j][t],L[k][t])
                            if q:PT.append(dict(shared=s,first_changed=t,first=i,second=j,others=(k,l),lambda_flip=str(q)))
                # A line for both changes must match a third term's normalized
                # coordinates in the two corresponding 2D spans. Cheaply
                # index candidate forms by pivot coordinates of support.
    by=Counter();chosen=[]
    for h in PT:
        q={h['first'],h['second'],*h['others']}
        if any(by[i] for i in q):continue
        chosen.append(h);by.update(q)
    print('flip excluding donor',N1,'opportunities, hits',len(PT),'disjoint',len(chosen),flush=True)
    (HERE/'d27-E20-border-W-scout.json').write_text(json.dumps(dict(direct=sorted(direct),strict_new_hits=PT,strict_disjoint=chosen,counts=dict(single_flip_one_used=N1)),indent=2))
if __name__=='__main__':run(sys.argv[1])
