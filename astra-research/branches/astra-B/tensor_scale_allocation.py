"""Classify feasible minimal 4-scaling allocations for the fixed 48-term tensor."""
from tensor_scale_lower import data,group_set,kappa,extend,twice
from itertools import product
import json
from pathlib import Path

def solve(E,caps,forced=None,forbidden=None):
 cL,cR,cP,cW=caps;caps3=(cL,cR,cP);seen=set();L=[q for j,q in E];rec=[]
 def level(g,v):return 2 if v in g else 1 if twice(v) in g else 0
 def search(H,R,w):
    s=(H,R,w)
    if s in seen:return False
    seen.add(s);G=tuple(group_set(x) for x in H)
    if any(kappa(h)>c for h,c in zip(H,caps3)):return False
    if forbidden:
        t,j=forbidden
        if twice(L[j][t]) in G[t]:return False
    missing=[(i,u,tuple(level(g,v) for g,v in zip(G,u))) for i,u in enumerate(L) if not (R>>i&1)]
    missing=[p for p in missing if sum(p[2])<2]
    if not missing:return True
    if len(missing)<=w:
        rec.append(('weights',[E[i][0] for i,u,lv in missing]));return True
    best=None
    for i,us,lv in missing:
        z=sum(lv);C=[]
        if w:C.append((H,R|(1<<i),w-1,('weight',E[i][0])))
        def jump(assign):
            gg=tuple(extend(g,us[t] if a==2 else twice(us[t])) if a else g for t,(g,a) in enumerate(zip(H,assign)))
            if any(kappa(h)>c for h,c in zip(gg,caps3)):return
            C.append((gg,R,w,('allocate',E[i][0],list(assign))))
        for t in range(3):
            if lv[t]<2:
                x=[0]*3;x[t]=2 if z==0 else (2 if lv[t]==1 else 1);jump(x)
        if z==0:
            for i0,j0 in [(0,1),(0,2),(1,2)]:
                x=[0]*3;x[i0]=x[j0]=1;jump(x)
        if best is None or len(C)<len(best):best=C
        if not best:return False
    for H,R,w,k in best:
        rec.append(k)
        if search(H,R,w):return True
        rec.pop()
    return False
 H=[(0,)]*3
 if forced:
    t,j,d=forced;H[t]=extend(H[t],L[j][t] if d==2 else twice(L[j][t]))
 ok=search(tuple(H),0,cW)
 return dict(caps=caps,possible=ok,states=len(seen),witness=rec if ok else [],forced=forced,forbidden=forbidden)

if __name__=='__main__':
 E,W=data();res=[]
 for cap in product(range(5),repeat=4):
    if sum(cap)!=4:continue
    z=solve(E,cap);res.append(z)
    if z['possible']:print('feasible',z,flush=True)
 feasible=[r['caps'] for r in res if r['possible']];ext=[]
 if feasible==[(2,2,0,0)]:
    for t in range(2):
        for j in range(len(E)):
            ext.append(dict(term=E[j][0],phase=t,order4=solve(E,feasible[0],forced=(t,j,2))['possible'],no_denominator=solve(E,feasible[0],forbidden=(t,j))['possible']))
 print('feasible allocations',feasible,'order4 possibilities',sum(x['order4'] for x in ext),'missing-half possibilities',sum(x['no_denominator'] for x in ext),flush=True)
 Path('TENSOR-SCALE-ALLOCATIONS-201.json').write_text(json.dumps(dict(demands=E,results=res,conditional=ext),indent=2)+'\n')
