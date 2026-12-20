"""Finite dimension profiles with two uncolored factors and independent differences."""
import collections,itertools,json
from pathlib import Path
C=[0,3,4,6,9,12,15];gap=[0,0,2,3,3,3,3]
def mask(m):return [int(m>>i&1)for i in range(4)]
# For each exceptional atom: cross U/W deficiencies in distinct colors
# would imply their evaluated product times an independent difference = 0.
P=[(mask(g),mask(h))for g,h in itertools.product(range(16),repeat=2)if
   not g or not h or (g==h and g.bit_count()==1)]
D=set()
for (g,h),(G,H) in itertools.combinations_with_replacement(P,2):
    a=tuple(x+y for x,y in zip(g,G));b=tuple(x+y for x,y in zip(h,H))
    if sum(a)+sum(b)<6:continue
    for A in itertools.product(*(range(x+1)for x in a)):
        for B in itertools.product(*(range(x+1)for x in b)):
            if sum(A)+sum(B)<6:continue
            R=tuple(sorted(zip(A,B)))
            if R<=tuple(sorted(zip(B,A))):D.add(R)
            else:D.add(tuple(sorted(zip(B,A))))
C0=[]
for s in itertools.product(range(3),repeat=8):
    k=sum(gap[x]for x in s)
    if k<=2:C0.append((s[:4],s[4:],k))
cnt=collections.Counter();out=[]
for d in sorted(D):
    A,B=zip(*d);S=sum(A)+sum(B);r=999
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
        r=min(r,n)
        if n<=-3:
            cnt[(S,n)]+=1
            X=dict(deficits=d,intersection_u=l,intersection_w=m,dims=[u,w],cell_bounds=H,total_delta=n)
            out.append(X)
print('coordinate choices',len(P),'deficiency profiles',len(D),'intersection profiles',len(C0),
      'survivors',len(out),'detail',cnt,flush=True)
for x in out[:12]:print(x)
with Path('FMM-A906-two-uncolored-generic-profiles.json').open('x')as f:
    json.dump(dict(num_deficiencies=len(D),num_intersections=len(C0),survivors=out),f,indent=2);f.write('\n')
