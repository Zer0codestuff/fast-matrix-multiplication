"""Overcount deficit/intersection profiles for two terms sharing V."""
import collections,itertools,json
from pathlib import Path
C=[0,3,4,6,9,12,15];gap=[0,0,2,3,3,3,3]
partitions=((0,1,2,3),(0,0,1,2),(0,0,1,1))
D=set()
for k in partitions:
    Z=max(k)+1
    for A,B in itertools.product(itertools.product(range(3),repeat=Z),repeat=2):
        if any(A[i]+B[j]>2 for i,j in itertools.permutations(range(Z),2)):continue
        P=tuple((A[i],B[i])for i in k)
        if sum(a+b for a,b in P)<6:continue
        assert sum(a+b for a,b in P)<=8
        R=tuple(sorted(P));S=tuple(sorted((b,a)for a,b in P))
        D.add(min(R,S))
C0=[]
for s in itertools.product(range(3),repeat=8):
    k=sum(gap[x]for x in s)
    if k<=2:C0.append((s[:4],s[4:],k))
out=[]
for d in sorted(D):
    A,B=zip(*d);S=sum(A)+sum(B)
    for l,m,D0 in C0:
        if D0>S-6:continue
        u,w=sum(l),sum(m)
        if not u or not w:continue
        S1=[u-x for x in A];S2=[w-x for x in B]
        if any(s<x for s,x in zip(S1,l))or any(s<x for s,x in zip(S2,m)):continue
        H=[]
        for a,b,o,p in zip(S1,S2,l,m):
            i,j=a-o,b-p
            H.append(max(i-C[p],j-C[o],i-a*p,j-b*o))
        n=sum(H)
        if n<=-3:
            X=dict(deficits=d,intersection_u=l,intersection_w=m,dims=[u,w],cell_bounds=H,total_delta=n)
            out.append(X)
print('deficiency profiles',len(D),'intersection profiles',len(C0),
      'survivors',len(out),flush=True)
for x in out[:48]:print(x)
with Path('FMM-A908-two-uncolored-collinear-profiles.json').open('x')as f:
    json.dump(dict(num_deficiencies=len(D),num_intersections=len(C0),survivors=out),f,indent=2);f.write('\n')
