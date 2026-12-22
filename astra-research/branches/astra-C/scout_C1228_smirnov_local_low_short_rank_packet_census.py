#!/usr/bin/env python3
"""Low-short-span packet census of the literal Smirnov13 Laurent tape."""
from itertools import combinations
from collections import Counter
import json
from pathlib import Path
from scout_C1223_width8_paired_smirnov_polar_centers import load

def rank(Z,p):
    z=[a.copy() for a in Z];n=len(z[0]);r=0
    for j in range(n):
        i=next((i for i in range(r,len(z)) if z[i][j]%p),None)
        if i is None:continue
        z[r],z[i]=z[i],z[r];b=z[r];q=pow(b[j],-1,p)
        for i in range(r+1,len(z)):
            f=(z[i][j]*q)%p
            if f:z[i]=[(a-u*f)%p for a,u in zip(z[i],b)]
        r+=1
        if r==len(z):break
    return r
def frames(T,t,p):
    W=[sorted({i for s in T for i,e,v in s[m]}) for m in range(3)]
    ans=[]
    for q in T:
        ans.append([[sum(c*pow(t,e,p) for j,e,c in f if i==j)%p for i in W[m]] for m,f in enumerate(q)])
    return ans
if __name__=='__main__':
    T=load();p=1009
    X=[frames(T,t,p) for t in (3,7,13)]
    out=[];stat=Counter()
    for k in range(2,14):
        for I in combinations(range(13),k):
            A=max(rank([f[i][1] for i in I],p) for f in X)
            if A>3:continue
            R=[max(rank([f[i][j] for i in I],p) for f in X) for j in (0,2)]
            d=[A]+R;stat[tuple(d)]+=1
            if A<=2 and min(R)<k or A==3 and 3*sum(R)//2<2*k:
                out.append((tuple(i+1 for i in I),d))
    print("screened packet candidates",len(out),out[:30])
    Path('C-FMM-1228-SMIRNOV13-PACKET-CENSUS-P1009.json').write_text(json.dumps(dict(stat=[(k,v) for k,v in stat.items()],candidates=out),indent=2)+'\n')
