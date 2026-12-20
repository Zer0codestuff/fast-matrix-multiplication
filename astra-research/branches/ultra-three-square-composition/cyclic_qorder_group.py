#!/usr/bin/env python3
"""Check common-factor packets over a monic quadratic integer order."""
from argparse import ArgumentParser
from collections import defaultdict, Counter
from itertools import product,combinations
from math import gcd
import hashlib,json,networkx as nx
from pathlib import Path

def mul(x,y,k):
    a,b=x;c,d=y
    return (a*c-b*d,a*d+b*c+k*b*d)
def read(p):
    with p.open() as f:
        n,r,k=map(int,next(f).split())
        T=[]
        for l in f:
            a=list(map(int,l.split()));i=2;U=[]
            for _ in range(3):
                L=a[i];i+=1
                U.append(tuple((a[j],(a[j+1],a[j+2]))for j in range(i,i+3*L,3)));i+=3*L
            assert i==len(a);T.append((tuple(a[:2]),tuple(U)))
        assert len(T)==r
        return n,k,T

def canon(F,k):
    for j,(a,b) in F:
        d=a*a+k*a*b+b*b
        if d in (-1,1):
            t=(d*(a+k*b),-d*b)
            V=tuple((j,mul(x,t,k))for j,x in F)
            assert all(mul((a,b),v,k)==x for (_,v),(_,x)in zip(V,F))
            return V
    d=gcd(*(a for _,x in F for a in x))
    s=1 if F[0][1] > (0,0) else -1
    return tuple((j,(a//(s*d),b//(s*d)))for j,(a,b)in F)

def splits(T,k):
    C=[defaultdict(list)for _ in range(3)]
    for j,(_,L) in enumerate(T):
        for i,F in enumerate(L):C[i][canon(F,k)].append(j)
    banks=[];used=set()
    for i,J in sorted(((i,tuple(J))for i in range(3)for J in C[i].values()if len(J)>3),key=lambda p:-len(p[1])):
        J=tuple(j for j in J if j not in used)
        if len(J)<4:continue
        banks.append((i,J));used.update(J)
    G=nx.Graph()
    for i in range(3):
        for J in C[i].values():
            for a,b in combinations([j for j in J if j not in used],2):
                if G.has_edge(a,b):G[a][b]['modes'].append(i)
                else:G.add_edge(a,b,modes=[i])
    return banks,[G.subgraph(J).copy()for J in nx.connected_components(G)]

def solve(S,c):
    P=[]
    for G in S:
        for u,v in G.edges():G[u][v]["weight"]=max(c[i]for i in G[u][v]['modes'])
        for u,v in nx.max_weight_matching(G,maxcardinality=False,weight="weight"):
            P.append((max(G[u][v]['modes'],key=lambda j:c[j]),tuple(sorted((u,v)))))
    return P

def rates(n,R,P):
    h=[Counter()for _ in range(3)]
    S=R
    for q,I in P:S-=len(I);h[q][len(I)]+=1
    # Mode q determines width on the opposite physical axis q+2. Any mode/axis
    # permutation can be chosen globally at a call for its sorted size order.
    def calc(e):return S+sum(m*w**(e/3)for H in h for w,m in H.items())
    lo,hi=2.70,2.85
    for _ in range(52):
        e=(lo+hi)/2
        if calc(e)>n**e:lo=e
        else:hi=e
    u=e/3-1e-8;kap=2*(1-u)+1e-6
    base=(S+sum(m*w**u for H in h for w,m in H.items()))*n**(-3*u)-1
    def gg(i,j):return base+sum(m*w**u*(w**(kap*(int(q==j)-int(q==i)))-1)for q,H in enumerate(h)for w,m in H.items())*n**(-3*u)
    return e,gg(0,2)+max(0,gg(0,1),gg(1,2)),[dict(sorted(H.items()))for H in h]

def main():
    a=ArgumentParser();a.add_argument("names",type=Path,nargs='+');a.add_argument('--tape-dir',type=Path);o=a.parse_args()
    for p in o.names:
        n,k,T=read(p);B,G=splits(T,k);R=len(T)
        print(n,R,'banks',[(i,len(J))for i,J in B],'graphs',Counter(map(len,G)),flush=True)
        cand=[]
        for x,y,z in [(1,1,1),(3,2,1),(5,3,1),(9,4,1),(13,8,1),(20,13,1),(20,17,1),(5,4,3),(10,9,8),(100,60,10),(101,100,99),(9,6,2)]:
            P=solve(G,(x,y,z))
            cnt=Counter(i for i,J in P)
            for D in (0,8,16,24,32,40,56,72,100,128,160):
                q=min(cnt,key=cnt.get);d=D
                Q=[]
                for i,J in P:
                    if i==q and d:d-=1
                    else:Q.append((i,J))
                P1=B+Q
                e,v,H=rates(n,R,P1)
                cand.append((e,v,H,(x,y,z,D),P1))
        out=min((Z for Z in cand if Z[1]<-1e-8),key=lambda x:x[0],default=None)
        if out is None:print('no stable drift',min(cand,key=lambda q:q[1])[:4],flush=True);continue
        e0,v,H,beta,P=out
        U=set()
        for i,J in P:
            assert len({canon(T[j][1][i],k)for j in J})==1
            assert all(j not in U for j in J);U.update(J)
        res=dict(n=n,R=R,file=p.name,source_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),
                 packs=H,tape=P,approx_rate=e0,approx_drift=v,selection=beta)
        print(n,R,e0,v,H,beta,flush=True)
        if o.tape_dir:
            with (o.tape_dir/(p.stem+'-groups.json')).open('x')as f:json.dump(res,f,separators=(',',':'),sort_keys=True);f.write('\n')
if __name__=="__main__":main()
