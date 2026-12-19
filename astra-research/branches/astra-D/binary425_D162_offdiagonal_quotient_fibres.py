"""Exact dyad quotient-fibre classification for the 4×2×5 matrix-multiplication tensor."""
from pathlib import Path
from collections import Counter
import json

def pair(a,b,width):
    z=0
    while a:
        v=a&-a;a^=v;z|=b<<((v.bit_length()-1)*width)
    return z

def trans(s,n,m):
    return sum(((s>>(i*m+j))&1)<<(j*n+i) for i in range(n)for j in range(m))

def slices():
    S=[]
    for i in range(4):
        for j in range(5):
            S.append((1<<(2*i*10+j))^(1<<((2*i+1)*10+5+j)))
    return S

def screen():
    # Quotient by the target slice space: remove each lower diagonal
    # coefficient using the tied upper diagonal coordinate.
    A=slices()
    pivot={a.bit_length()-1:a for a in A}
    P=[[pivot.get(i*10+j,0)^(1<<(i*10+j)) for j in range(10)]for i in range(8)]
    L={}
    for a in range(1,256):
        x=[0]*10
        for i in range(8):
            if a>>i&1:
                for j in range(10):x[j]^=P[i][j]
        D=[0]*1024
        for b in range(1,1024):
            q=b&-b;y=D[b^q]^x[q.bit_length()-1];D[b]=y
            assert y
            L.setdefault(y,[]).append((a,b))
    N=Counter(map(len,L.values()))
    assert N=={1:258075,2:1395},N
    paircount=Counter()
    for data in L.values():
        if len(data)==1:continue
        (a,b),(c,d)=data
        a,ai=next((x,u)for x in range(1,16)for u in range(1,4)if pair(x,u,2)==a)
        c,ci=next((x,u)for x in range(1,16)for u in range(1,4)if pair(x,u,2)==c)
        b,bi=next((y,v)for y in range(1,32)for v in range(1,4)if pair(v,y,5)==b)
        d,di=next((y,v)for y in range(1,32)for v in range(1,4)if pair(v,y,5)==d)
        assert a==c and b==d
        assert (ai&bi).bit_count()%2==1 and (ci&di).bit_count()%2==1
        assert ((ai&di).bit_count()%2|(ci&bi).bit_count()%2)==0
        paircount[a,b]+=1
    assert len(paircount)==15*31 and set(paircount.values())=={3}
    return {'distinct_nonzero_quotient_classes':len(L),'fibres':dict(N),'double_classes_by_physical_outer_ray':3,'physical_outer_rays':len(paircount),'unique_if_internal_dim_at_least':3}
if __name__=='__main__':
    out=screen(); print(out,flush=True)
    Path('binary425-D162-offdiagonal-quotient-fibres.json').write_text(json.dumps(out,indent=2)+'\n')
