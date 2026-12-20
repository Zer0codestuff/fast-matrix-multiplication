"""Reconstruct the first positive constant-contact rank14 seed and verify globally."""
import collections,itertools,json
from pathlib import Path
src=open('fmm_a793_three_helper_bridge_lift.py').read().split("out=[];t0=")[0]
exec(src)
K=json.load(open('FMM-A803-four-helper-shift-contacts-result.json'))['results'][0]
assert K['contact']==[[0,50335104],[1,4329327037952]]
m,pairs=next((int(s.split()[1]),s.split()[2:])for s in open(K['result_log'])if s.startswith('basis '))
assert m==64 and len(pairs)==13
maps=[comp([x[k]for x in base])for k in range(3)]
def loc(k,x):
 return coords(x,maps[k][0])
Q0=[tuple(loc(k,x)for k,x in enumerate(v))for v in base]
a0,b0=[loc(k,x)for k,x in K['contact']]
Y=[xr(pair(v,w,8)for u,v,w in Q0 if u>>i&1)^((pair(b0,m,8))if a0>>i&1 else 0)for i in range(11)]
C=[(int(u)<<64)^int(v)for u,v in (s.split(':')for s in pairs)]
R,J=comp(C);assert len(J)==13
U=[0]*13
for i,y in enumerate(Y):
 c=coords(y,R);assert c is not None
 for j in bits(c):U[j]|=1<<i
W=[(u,*fac(c,8))for u,c in zip(U,C)];assert all(all(w)for w in W)
W.append((a0,b0,m))
X=[tuple(xr(maps[k][1][i]for i in bits(x))for k,x in enumerate(w))for w in W]
verify(F0+X);assert len(F0+X)==313
O=json.load(open(N))
f='FMM-A804-new-crossing-fixed-contact-exact-F2-313.json'
with open(f,'x')as file:
 json.dump(dict(n=O['n'],m=313,**{s:[[int(w[k]>>j&1)for j in range(D[k])]for w in F0+X]
           for k,s in enumerate('uvw')}),file,separators=(',',':'));file.write('\n')
print(f,'exact F2 rank-313 construction; 13-term perturbed active block + correction',K['contact'],m,flush=True)
