"""Exact mod-101 Koszul obstruction search; rank estimates are lower bounds over Q."""
from itertools import product,combinations
from random import Random
from math import comb
import json
P=101
rand=Random(625)
INV=[0]+[pow(i,-1,P) for i in range(1,P)]
base=[(0,0,0),(0,1,1),(1,2,1),(2,2,2)]
raw=[tuple(3*x+y for x,y in zip(s,t)) for s,t in product(base,repeat=2)]
def rk(cols):
    D={}
    for col in cols:
        col={i:x%P for i,x in col.items() if x%P}
        while col:
            p=min(col);s=col[p]
            if p not in D:
                q=INV[s];D[p]={i:q*z%P for i,z in col.items()};break
            for i,z in D[p].items():
                a=(col.get(i,0)-s*z)%P
                if a:col[i]=a
                else:col.pop(i,None)
    return len(D)
def koszul(a,p,axes,M):
    basis=[v for v in range(1<<a) if v.bit_count()==p]
    target={v:j for j,v in enumerate(v for v in range(1<<a) if v.bit_count()==p+1)}
    Sp={k:[] for k in range(9)}
    for t in raw:
        i,j,l=[t[k] for k in axes]
        for s in range(a):
            if M[s][i]:Sp[j].append((s,l,M[s][i]))
    def cs():
        for v,j in product(basis,range(9)):
            column={}
            for s,l,c in Sp[j]:
                if v>>s&1:continue
                q=9*target[v|1<<s]+l
                column[q]=column.get(q,0)+(-1 if (v&((1<<s)-1)).bit_count()%2 else 1)*c
            yield column
    return rk(cs())
reports=[]
for axes in [(0,1,2),(1,2,0),(2,0,1)]:
    for a in range(3,10):
        for p in range(1,a-1):
            trials=([tuple(range(9))] if a==9 else [tuple(range(a)),tuple(range(9-a,9))]+[None]*3)
            for test,s in enumerate(trials):
                if s is not None:M=[[int(i==j) for j in range(9)] for i in s]
                else:M=[[rand.randrange(P) for j in range(9)] for i in range(a)]
                r=koszul(a,p,axes,M);z=comb(a-1,p)
                reports.append(dict(axes=axes,a=a,p=p,test=test,rank=r,unit=z,lower=(r+z-1)//z))
print(json.dumps(dict(high=max(q['lower'] for q in reports),profiles=reports),indent=2))
