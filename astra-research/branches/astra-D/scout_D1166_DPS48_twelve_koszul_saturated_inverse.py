#!/usr/bin/env python3
"""Saturated 220-rank Koszul image, inverse linear test on projected rank-one dyads."""
from pathlib import Path
src=Path('scout_D1164_DPS48_twelve_arc_polar_koszul_ranks.py').read_text()
exec(src[:src.index('L=[]')])
from itertools import product,combinations,permutations
X=compress(OO);assert X.shape==(8,8,8)
Z=[]
for pr in permutations(range(3)):
  Y=X.transpose(pr)
  for t in range(3):
    R=np.array([[r.randrange(P)for _ in range(8)]for __ in range(7)],np.int64)
    A=(R@Y.reshape(8,64)%P).reshape(7,8,8)
    a,b,c=A.shape;p=3
    U=list(combinations(range(a),p));V=list(combinations(range(a),p+1));D={v:i for i,v in enumerate(V)}
    E=np.zeros((len(V)*c,len(U)*b),np.int64)
    for j,u in enumerate(U):
      for k in range(a):
        if k in u:continue
        q=D[tuple(sorted(u+(k,)))]
        E[q*c:(q+1)*c,j*b:(j+1)*b]+=(-1)**sum(t<k for t in u)*A[k].T
    Q,d=mod(E.T%P,P).nullspace()
    assert d==60,d
    K=np.array([[int(Q[i,j])for i in range(len(V)*c)]for j in range(d)],np.int64).reshape(d,len(V),c)
    L=np.zeros((len(U),d,a,c),np.int64)
    for j,u in enumerate(U):
      for k in range(a):
        if k in u:continue
        q=D[tuple(sorted(u+(k,)))]
        L[j,:,k,:]=(-1)**sum(t<k for t in u)*K[:,q,:]
    U0,d0=mod(L.reshape(len(U)*d,a*c)%P,P).nullspace()
    print(pr,t,'saturated inverse space dimensions',d0,flush=True)
    U1=[[[int(U0[h*c+w,k])for w in range(c)]for h in range(a)]for k in range(d0)]
    Z.append(dict(pr=pr,t=t,R=R.tolist(),koszul_nullity=d,rank_one_support_kernel=U1))
    if not d0:break
  if not d0:break
s=json.dumps(Z,separators=(',',':'))+'\n';p=Path('scout-D1166-DPS48-twelve-koszul-saturated-inverse.json');p.write_text(s)
print(sha256(s.encode()).hexdigest())
