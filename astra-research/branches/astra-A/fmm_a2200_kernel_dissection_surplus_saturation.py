#!/usr/bin/env python3
"""Exhaustive survivor subspace classification for the actual A2199 five-edge quotient."""
from pathlib import Path
from itertools import product,combinations
import json
from fmm_a1992_KW_rank153_F2_mod4_audit import rank

def space(G):
 X=[0]
 for u in G:X+=[u^v for v in X[:]]
 return frozenset(X)

def quot(S):
 K={u:u for u in range(16)}
 for u in range(16):
    K[u]=min(u^v for v in S)
 return K

def pair(x,y):
 return sum(y<<(4*i)for i in range(4)if x>>i&1)

def gen():
 l={frozenset({0}):[]}
 while True:
    j=len(l)
    for X,P in list(l.items()):
        for v in range(1,16):
            if v in X:continue
            r=X|frozenset(v^x for x in X)
            if r not in l:l[r]=list(P)+[v]
    if j==len(l):break
 return l

def main():
 P=gen();assert len(P)==67
 total=0;good=0
 for E,eb in P.items():
    u=quot(E)
    for F,fb in P.items():
       e,f=len(eb),len(fb)
       if e+f>4:continue
       v=quot(F);total+=1
       r=rank([pair(u[1<<i],v[1<<i])for i in range(4)]+[pair(u[2],v[8])])
       z=5-r;assert z<=e+f+1
       em={i for i in range(4)if 1<<i in E};fm={i for i in range(4)if 1<<i in F}
       expected=len(em)==e and len(fm)==f and not (em&fm) and (1 in em or 3 in fm)
       assert (z==e+f+1)==expected
       good+=expected
 G=[]
 for M in product(range(3),repeat=4):
    if M[1]!=1 and M[3]!=2:continue
    G.append(dict(U=[i for i,v in enumerate(M)if v==1],W=[i for i,v in enumerate(M)if v==2],blind=[i for i,v in enumerate(M)if not v]))
 assert len(G)==good
 print('independent pairs',total,'extremal',good,flush=True)
 Path('FMM-A2200-core17-exact-surplus-masks-result.json').write_text(json.dumps(dict(subspaces=len(P),pairs=total,masks=G),indent=2)+'\n')
if __name__=='__main__':main()
