"""Coarse exact price profiles for three uncolored atoms with all differences independent."""
import collections,itertools,json
from pathlib import Path
C=[0,3,4,6,9,12,15];gap=[0,0,2,3,3,3,3]
def mask(m):return [int(m>>i&1)for i in range(4)]
P=[(mask(g),mask(h))for g,h in itertools.product(range(16),repeat=2)if
   not g or not h or (g==h and g.bit_count()==1)]
D=set()
for K in itertools.combinations_with_replacement(P,3):
    cap=tuple(sum(Q[0][i]for Q in K)for i in range(4))+tuple(sum(Q[1][i]for Q in K)for i in range(4))
    if sum(cap)<8:continue
    for A in itertools.product(*(range(x+1)for x in cap)):
        if sum(A)<8:continue
        X=A[:4];Y=A[4:]
        D.add(min(tuple(sorted(zip(X,Y))),tuple(sorted(zip(Y,X)))))
C0=[]
for s in itertools.product(range(4),repeat=8):
    k=sum(gap[x]for x in s)
    if k<=4:C0.append((s[:4],s[4:],k))
out=collections.Counter();profiles={}
for d in sorted(D):
    A,B=zip(*d);S=sum(A)+sum(B)
    for l,m,D0 in C0:
        if D0>S-8:continue
        u,w=sum(l),sum(m)
        R0=[(u,w)]if D0+12>12 or S<12 else [(u,w),(u+1,w),(u,w+1)]
        for u,w in R0:
            if not u or not w:continue
            U=[u-x for x in A];W=[w-x for x in B]
            if any(s<x for s,x in zip(U,l))or any(s<x for s,x in zip(W,m)):continue
            H=[]
            for a,b,o,p in zip(U,W,l,m):
                i,j=a-o,b-p
                H.append(max(i-C[p],j-C[o],i-a*p,j-b*o))
            n=sum(H)
            if n<=-4:
                X=(S,u,w,n);out[X]+=1
                profiles.setdefault(X,dict(deficits=d,intersection_u=l,intersection_w=m,dims=[u,w],cell_bounds=H,total_delta=n))
print('deficiency shapes',len(D),'intersection shapes',len(C0),
      'survivors',sum(out.values()),'aggregate classes',len(out),flush=True)
for X,n in sorted(out.items()):print(X,n,profiles[X])
with Path('FMM-A915-three-uncolored-generic-profiles.json').open('x')as f:
    json.dump(dict(num_deficiencies=len(D),num_intersections=len(C0),
              survivors=[dict(count=n,example=profiles[X])for X,n in sorted(out.items())]),f,indent=2);f.write('\n')
