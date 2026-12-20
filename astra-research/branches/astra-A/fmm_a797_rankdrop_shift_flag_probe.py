"""Look for a 13-term factorization of the exceptional rank-drop shift."""
import collections,itertools,json,sys
from pathlib import Path
src=open('fmm_a793_three_helper_bridge_lift.py').read().split("out=[];t0=")[0]
exec(src)
assert all(k in globals() for k in ['maps']) if False else True
axes,H=cases[0]; R=[T0[h]for h in H]; maps=[comp([x[k]for x in base])for k in axes]
B=[len(P)for Z,P in maps];d,e,g=B
for t,idx in enumerate([[2],[1,2],[1,0]]):
 Z,P=maps[t]
 for i in idx:extend(Z,P,R[i][axes[t]])
def cs(t):return tuple(coords(t[k],Z)for k,(Z,_) in zip(axes,maps))
H0=list(map(cs,R))
aa,bb=H0[0][0],H0[0][1]^(1<<e);dd=H0[1][0]^(1<<d);cc=H0[2][2]^(2<<g)
assert aa==dd
w0=32; M=pair(bb,w0,g)
W=list(map(cs,base));d0,e0,g0=B
Y=[xr(pair(v,w,g)for u,v,w in W if u>>i&1)^(M if aa>>i&1 else 0)for i in range(d)]
BY,LY=comp(Y);assert len(BY)==10
Q=set((v,w)for S in seeds for u,v,w in map(cs,S))
F=json.load(open('FMM-A779-multiple-grade-span-axis0-candidates0-1-2-seed2.json'));assert F['status']=='unsatisfiable'
for r in F['known_atoms']+F['new_atoms']:
 u,v=map(int,r[:2]);x=coords(u,maps[1][0]);y=coords(v,maps[2][0])
 if x is None or y is None or x>=1<<e or y>=1<<g:continue
 assert x and y;Q.add((x,y))
print('observed intrinsic paired atoms',len(Q),flush=True)
# Obtain the complete rank-one fibre inside the span of every observed pair.
Q=list(sorted(Q));P=[pair(v,w,g)for v,w in Q];E,PE=comp(P);print('ambient paired rank',len(E),flush=True)
history=dict(atoms=[],basis=PE,target=Y,dim=B,return_coords=[P for _,P in maps],
             shifted_local_rows=Y,shift=w0,a=aa,b=bb)
for v,w in itertools.product(range(1,1<<e),range(1,1<<g)):
 c=coords(pair(v,w,g),E)
 if c is not None:history['atoms'].append([v,w,c])
YY=[coords(y,E)for y in Y];assert all(x is not None for x in YY)
print('complete dictionary',len(history['atoms']),flush=True)
with open('FMM-A797-rankdrop-shift-exact-dictionary.json','x')as f:json.dump(history,f,indent=2);f.write('\n')
with open('FMM-A797-rankdrop-shift-flags.txt','x')as f:
 print(1,file=f);print(len(E),14,len(history['atoms']),len(YY),file=f);print(*(c for v,w,c in history['atoms']),file=f);print(*YY,file=f)
