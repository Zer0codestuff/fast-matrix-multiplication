#!/usr/bin/env python3
"""All rational projective parameters: pair-span obstruction via one good whole-line prime."""
from pathlib import Path
src=Path('scout_D1175_DPS48_original_24_arc_direct_specializations.py').read_text()
exec(src[:src.index('B=[]')])
P0=np.zeros((4,3,336,64),np.int64)
A0=np.zeros((3,336,64),np.int64)
for a,h in product(range(3),range(336)):
 M=int(max(f.degree()for f in Jp[a][h]if f))
 q=[[[Fraction(str(f.nth(j)))for j in range(4)]for f in Jp[a][h]]][0]
 n=lcm(*(x.denominator for v in q for x in v)) if False else __import__('math').lcm(*(x.denominator for v in q for x in v))
 X=np.array([[int(n*x)for x in v]for v in q],np.int64).T
 g=int(np.gcd.reduce(X.ravel()))
 P0[:,a,h]=X//g
 A0[a,h]=P0[M,a,h]
Z=[]
for p in [2,3,5,7,11,13,17,19,23,29,31]:
    ranks=[]
    for t in range(p+1):
       if t==p:X=A0%p
       else:X=sum(pow(t,i,p)*P0[i]for i in range(4))%p
       r=[]
       for a,b in combinations(range(3),2):
           Q=(X[a,:,:,None]*X[b,:,None,:]).reshape(336,4096)%p
           r.append(mod(Q,p).rank())
       ranks.append(r)
    m=np.min(np.array(ranks),axis=0).tolist()
    F=[(t,u)for t,u in enumerate(ranks)if min(u)<336]
    print(p,m,F,flush=True)
    Z.append(dict(p=p,per_mode_min=m,bad_points=F,all_point_ranks=ranks))
    if m==[336]*3:break
s=json.dumps(Z,separators=(',',':'))+'\n';p=Path('scout-D1186-DPS48-24-arc-rational-pair-rank.json');p.write_text(s)
print(sha256(s.encode()).hexdigest())
