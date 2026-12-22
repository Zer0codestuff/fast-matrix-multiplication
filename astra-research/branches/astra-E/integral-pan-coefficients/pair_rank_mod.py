#!/usr/bin/env python3
from pair_dependencies import *
def rk(F,a,prime=65521):
    D=defaultdict(dict)
    for k,t in enumerate(F):
        for i,v in t[(a+1)%3].items():
            for j,w in t[(a+2)%3].items():D[i,j][k]=(v*w)%prime
    R={}
    for x in sorted(D,key=lambda x:len(D[x])):
        v=D[x]
        while v:
            u=min(v);t=v[u]
            if u not in R:
                c=pow(t,-1,prime)
                R[u]={i:z*c%prime for i,z in v.items()}
                break
            for i,z in R[u].items():
                a=(v.get(i,0)-t*z)%prime
                if a:v[i]=a
                else:v.pop(i,None)
    return len(R)
if __name__=='__main__':
    for q,g in [(2,1),(3,1),(4,1),(5,1),(4,2),(5,2),(6,3),(7,3)]:
        n,core,T,C=family(q,g)
        V=merge(T)
        print(n,q,g,len(V),tuple(rk(V,j)for j in range(3)),flush=True)
