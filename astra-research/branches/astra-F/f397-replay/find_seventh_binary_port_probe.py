from pathlib import Path
from itertools import product
import json
root=Path(__file__).parent.parent
b={};exec((root/'f394-replay/scout_multiway_boolean_port_gadget.py').read_text().split('def main():')[0],b)
R=b['R'];mp=b['MUL']
o=json.loads((root/'f394-replay/boolean_port_scout.json').read_text());A=o['A'];u=o['u'];N=len(u)
ok=[{}, {}, {}]
W0=list(product(range(2),repeat=N+1))
def evalcheck(B,S,what,ds,zn=None):
    k=len(S)
    for W in W0:
        if W in ok[what]:continue
        ww=[W[i]^((what==1)*W[-1]*u[i]) for i in S]
        r,sol=R([row+[x]for row,x in zip(B,ww)],k,True)
        if sol is None:continue
        if what==2:
            z=0
            for x,y in zip(zn,ww):z^=mp[x][y]
            if z!=W[-1]:continue
        y=0
        for x,p in zip(sol,ww):y^=mp[x][p]
        # y is bordered diagonal in B itself, not before subtracting t·u uᵀ.
        ok[what][W]=(ds,y^(int(what==1)*W[-1]))

for ds in product(range(5),repeat=N):
    S=[i for i in range(N) if ds[i]<4];k=len(S);delta=N-k
    if delta>4:continue
    for t in (0,1):
        if delta>3:continue
        B=[[(ds[x] if x==y else A[x][y])^(t*u[x]*u[y]) for y in S]for x in S]
        r,z=R([row+[u[x]]for row,x in zip(B,S)],k,True)
        if delta+r==3 and z is None:evalcheck(B,S,t,ds)
    B=[[ds[x] if x==y else A[x][y] for y in S]for x in S]
    r,z=R([row+[u[x]]for row,x in zip(B,S)],k,True)
    if delta+r==4 and z is not None:
        p=0
        for x,j in zip(z,S):p^=mp[x][u[j]]
        if p==0:evalcheck(B,S,2,ds,z)

win=sorted(set(ok[0])&set(ok[1])&set(ok[2]))
win=[w for w in win if any(w)]
out={str(w):[ok[i][w] for i in range(3)] for w in win}
print(json.dumps(dict(count=len(win),witnesses=out),indent=2))
Path(__file__).with_name('seventh_probe_result.json').write_text(json.dumps(dict(count=len(win),witnesses=out),indent=2)+'\n')

