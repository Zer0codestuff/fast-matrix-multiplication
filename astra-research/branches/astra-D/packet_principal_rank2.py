"""Exact rank-2-in-the-tangent-quotient test for the only unsaturated Smith packet."""
from pathlib import Path
from itertools import product
from verify_tensor import read
from invariant_gauge import val3,norm
import json
IDS=(65,117,147,306)
F=Path('../astra-A/FMM-A36-target-first-scheme.json')
shape,T,_,_,h=read(F)
items=[norm(T[i][1:],T[i][0]) for i in IDS]
assert [val3(w) for w,v in items]==[-2,-1,-1,-1]
def chart(vectors):
    row={};out=[];N=max(i for v in vectors for i,x in v)+1
    for v in vectors:
        x=[0]*N
        for i,k in v:x[i]=k%3
        t={}
        for i,(V,j) in row.items():
            w=x[i]
            if w:
                t[j]=w
                x=[(u-w*v)%3 for u,v in zip(x,V)]
        if any(x):
            p=next(i for i,v in enumerate(x) if v)
            scale=x[p]
            t[len(row)]=scale
            row[p]=([v*scale%3 for v in x],len(row))
        out.append(t)
    return [[t.get(j,0) for j in range(len(row))] for t in out]
axes=[[vis[j] for w,vis in items] for j in range(3)]
Q=[chart(v) for v in axes];dims=list(map(lambda l:len(l[0]),Q))
act=[p for p in product(*(range(d) for d in dims)) if sum(x!=0 for x in p)>=2]
def term(V):
    a,b,c=V
    return tuple(a[i]*b[j]*c[k]%3 for i,j,k in act)
def calc(s,u,v):return tuple((a+s*b)%3 for a,b in zip(u,v))
target=(0,)*len(act)
for j,(w,_) in enumerate(items[1:],start=1):
    assert (3*w).denominator==1
    target=calc(int(3*w),target,term([q[j] for q in Q]))
basis=[list(product(range(3),repeat=r)) for r in dims]
def projective(b):
    return [v for v in b if next((x for x in v if x),0)==1]
A={}
for v in product(*(projective(b) for b in basis)):
    for s in (1,2):
        t=tuple(s*x%3 for x in term(v))
        A.setdefault(t,(s,v))
zero=(0,)*len(act);A.setdefault(zero,(0,tuple(b[0] for b in basis)))
mates=[];raw_total=0
for a,aa in A.items():
    b=calc(-1,target,a)
    if b in A and a<=b:
        mates.append((aa,A[b]));raw_total+=1
# Two pole-2 summands whose leading sum is one rank-one tensor share
# both lines in two axes. Quotient those lines simultaneously; neither
# pole-2 summand survives to the pole-1 layer. A third pole-1 term would
# force the projected target rank <= 1, detected by any nonzero 2-minor.
Z=dict(zip(act,target))
def obstruction(single):
    ext=[j for j in range(3) if j!=single]
    sel=[t for t in act if t[ext[0]] and t[ext[1]]]
    for axis0 in range(3):
        others=[j for j in range(3) if j!=axis0]
        for x,y in product(sel,repeat=2):
            if x[axis0]==y[axis0]:continue
            u=list(x);v=list(y)
            u[axis0]=y[axis0];v[axis0]=x[axis0]
            vals=[Z[x],Z[y],Z[tuple(u)],Z[tuple(v)]]
            det=(vals[0]*vals[1]-vals[2]*vals[3])%3
            if det:return dict(unrestricted_axis=single,flat_axis=axis0,
                support=[x,y,tuple(u),tuple(v)],entries=vals,minor=det)
    raise RuntimeError('No obstruction in one pair projection')
obs=[obstruction(k) for k in range(3)]
out=dict(packet=list(IDS),sha=h,mode_dims=dims,chart=Q,quotient_coords=act,
    quotient_target=target,distinct_atoms=len(A),completed_unordered_pairs=raw_total,
    example=mates[:4], two_pole2_pair_quotient_witnesses=obs)
Path('packet_principal_rank2_result.json').write_text(json.dumps(out,indent=2)+'\n')
print(out)
