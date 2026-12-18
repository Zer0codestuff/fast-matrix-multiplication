"""Small independent construction/operation-count verifier for E12-CUBIC-SAVING."""
from collections import defaultdict,deque
from itertools import product
from pathlib import Path
import json

def coord(s):
    v=[0]*12
    for i,x in enumerate(s):
        if x:v[4*i+abs(x)-1]=1 if x>0 else -1
    return tuple(v)

def direction(seq):
    s=next((x for x in seq if x),0)
    return tuple(-x for x in seq) if s<0 else tuple(seq)

def phase_forms(p):
    forms=[]
    for c in (0,3):
        a,b=((2,1) if c==0 else (1,2))
        for t in range(3):
            y=(t-p)%3;v=[0]*3
            v[y]=-(c+1);v[(y+1)%3]=a+1;v[(y+2)%3]=b+1
            forms.append(direction(v))
        forms.append((c+1,)*3)
    return set(forms)

def template():
    D=json.loads(Path('E12-STEINER-ONE-ARC.json').read_text())[0];G=defaultdict(set)
    for x,y,c in D['edges']:
        a,b=tuple(x),tuple(y);assert a!=b
        G[a].add((b,c));G[b].add((a,c))
    roots={a for a in G if sum(bool(x) for x in a)<=1}
    z=(0,)*3;Q=deque([z]);seen={z};paid=0;S=set()
    assert z in roots and sum(map(len,G.values()))==2*(len(G)-1)
    while Q:
        a=Q.popleft()
        for b,w in G[a]:
            if b in seen:continue
            seen.add(b);Q.append(b);v=coord(b);u=coord(a)
            L=[tuple(y-s*x for x,y in zip(u,v)) for s in (-1,1)]
            D0=[d for d in L if len({i//4 for i,x in enumerate(d) if x})==1]
            assert D0
            d=min(D0,key=lambda q:sum(abs(x) for x in q));nz=[i for i,x in enumerate(d) if x]
            assert max(abs(x) for x in d)==1
            if len(nz)==2:S.add(direction(d[(nz[0]//4)*4:(nz[0]//4+1)*4]))
            assert w==int(a not in roots or b not in roots);paid+=w
    assert seen==set(G) and paid==15
    for p in (0,1,2):assert phase_forms(p)<=seen
    assert S=={(1,1,0,0),(0,1,0,1),(0,1,-1,0),(1,0,1,0),(1,0,0,-1)}
    return dict(paid_local_gates=paid,one_arc_shared_deltas=sorted(S),templates_checked=3)
def rank(d):return (8*d**3+36*d*d-83*d-42)//3
def c(d):
    r=rank(d);m=d-6
    pre=7*r+64*d*d+813*d-705
    ledger=pre-12*d*d+10*d+5-24*d*d+24*d+12-9*(d-1)*(d-2)-m*(m-1)*(m-8)-4*d*d+16*d-18
    assert ledger==7*r-d**3+42*d*d+666*d-136
    return ledger
def delta(d,b):return ((2*d-5)*(2*d)**2-rank(d))*(2*b-1)-(c(d)-(2*d-5)*(2*d)*(2*d-1))
if __name__=='__main__':
    proof=template();cross={}
    for b in range(2,7):
        d=next(i for i in range(13,1000) if delta(i,b)>0)
        v=[delta(d+j,b) for j in range(4)];w=[v[j+1]-v[j] for j in range(3)];u=[w[j+1]-w[j] for j in range(2)]
        assert w[0]>0 and u[0]>0 and u[1]>u[0]
        cross[b]=dict(d_min=d,positive_margin=v[0],previous=None if d==13 else delta(d-1,b))
    D=dict(bound='7r-d^3+42d^2+666d-136',crossover=cross,examples=[dict(d=i,rank=rank(i),linear=c(i)) for i in (13,25,40,67,100)],template=proof)
    Path('E12-CUBIC-SAVING-BUDGET.json').write_text(json.dumps(D,indent=2)+'\n');print(D,flush=True)
