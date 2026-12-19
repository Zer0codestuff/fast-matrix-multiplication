"""Matched exact grouped shears and direct incidence-aware band valuation, cap64 examples."""
from pathlib import Path
from itertools import product,combinations,permutations
from collections import defaultdict
import json,time,sys,math
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_array
from regroup_E35_band_matched import leaves,HERE,E
from compare_E35_ragged_band_lift import e35_two
from scout_E35_outer_band_shears import check,modify,support,widths,read,ROOT

def extents(T,W):
    return [tuple(min(max(W[i][a]for a,b in R[i]),max(W[i][b]for a,b in R[(i+2)%3]))for i in range(3))for R in T]
def profiles(T,W,Q):
    E0=extents(T,W);R=[]
    for j,I in Q['groups']:
        a,b,c=j,(j+1)%3,(j+2)%3;K=tuple(sum(E0[u][t]for u in I)if t==c else max(E0[u][t]for u in I)for t in range(3));S=tuple(sorted(K));n=S[-1];d=n//2
        w0=w1=0
        if n%2 and S==(n-1,n-1,n) and K.index(n) in (a,b):
            k=K.index(n);leg=c if k==a else b
            for u in I:
                z=E0[u][c]
                if E0[u][k]<n:w0+=z;w1+=z;continue
                if k==a:
                    h=max(W[c][x]for x,y in T[u][leg]if W[k][y]>=n)
                else:
                    h=max(W[c][y]for x,y in T[u][leg]if W[k][x]>=n)
                w1+=max(0,z-h)
        R.append((j,tuple(I),K,d,w0,w1))
    return E0,R
def solve(ext,GP,L,mode,cap):
    D=[L[tuple(sorted(X))]for X in ext];full=sum(D);H=[];n=len(ext)
    for i,(j,I,K,d,w0,w1) in enumerate(GP):
        old=L[tuple(sorted(K))]
        w=w0 if mode==1 else w1
        if w:
            saving=d*w if mode>0 else 2*min(w,d)+int(w>=d)
            r=min(old,e35_two(2*d+1)-saving)
        else:r=old
        s=sum(D[u]for u in I)-r
        if s>0:H.append((i,j,I,K,r,s,w0,w1))
    if full-sum(h[5]for h in H)>=cap:return None
    if not H:return dict(rank=full,groups=[])
    u=[];v=[]
    for i,h in enumerate(H):
        for j in h[2]:u.append(j);v.append(i)
    A=coo_array((np.ones(len(u)),(np.asarray(u,dtype=np.int32),np.asarray(v,dtype=np.int32))),shape=(n,len(H))).tocsc()
    obj=np.asarray([-h[5]for h in H],dtype=float);result=milp(obj,integrality=np.ones(len(H)),bounds=Bounds(0,1),constraints=LinearConstraint(A,0,1),options={'mip_rel_gap':0.0,'time_limit':5})
    assert result.x is not None
    J=[h for h,z in zip(H,result.x,strict=True)if z>=.5];S=sum(h[5]for h in J)
    assert len({i for h in J for i in h[2]})==sum(len(h[2])for h in J)
    rank=full-S
    if rank>=cap:return None
    assert result.status==0 and math.ceil(-result.mip_dual_bound-1e-8)==S
    return dict(rank=rank,groups=J,ext=ext)
def run(wide=False):
    begins=time.monotonic();L=leaves();control=json.loads((HERE/'B-E35-STRONG-RAGGED-BAND-REMATCH-CAP64-broad-placements.json').read_text())
    F=json.loads((E/'F03-OUTER-COMMON-GROUPING-cap64-mode1.json').read_text())['sources']
    den={j['file']:j for j in F}
    lib={r['file']:r for r in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if r.get('file')}
    chosen=[U for U in control['wins']if tuple(U['ordered'])in ((49,64,39),(49,64,40),(28,44,49)) and ('--28' not in sys.argv or U['ordered'][0]==28)]
    results=[]
    for U in chosen:
        D=tuple(U['ordered']);A=den[U['outer']];Q=tuple(A['shape'])
        T=tuple(tuple(tuple(int(v)for v in V)for V in O)for O in read(Q,lib[U['outer']]));assert len(T)==A['rank']
        check(T,Q);assert len(A['groups'])>0
        axes=[[(k,a,b,v)for a,b in permutations(range(q),2)for v in (-1,1)]for k,q in enumerate(Q)]
        V=[()]+[(a,)for X in axes for a in X]
        if wide:V.extend((a,b)for i,j in combinations(range(3),2)for a,b in product(axes[i],axes[j]))
        eligible=list(product(*(widths(n,q)for n,q in zip(D,Q,strict=True))))
        seen=set();memo={};good=0;audit=0
        rank=[U['old_best'],U['rank'],U['rank']];plans=[None]*3
        for B in V:
            Z=T
            for move in B:Z=modify(Z,Q,*move)
            R=support(Z,Q)
            if R in seen:continue
            seen.add(R);check(Z,Q)
            for W in eligible:
                ext,GP=profiles(R,W,A)
                sig=tuple(ext),tuple((w0,w1)for j,I,K,d,w0,w1 in GP)
                if sig in memo:continue
                memo[sig]=True;audit+=sum(w1>w0 for j,I,K,d,w0,w1 in GP)
                for mode in range(3):
                    found=solve(ext,GP,L,mode,rank[mode])
                    if found is None:continue
                    rank[mode]=found['rank'];plans[mode]=dict(shears=B,widths=W,**found)
        out=dict(shape=D,source=U['outer'],stencils=len(seen),cases=len(memo),additional_per_slot_hole_instances=audit,weak_incidence=rank[0],strong_ext_only=rank[1],strong_incidence=rank[2],plans=plans)
        results.append(out)
        print({k:v for k,v in out.items()if k!='plans'},flush=True)
    name=HERE/f"B-E35-MATCHED-GROUPED-SHEAR-PALETTE-{'double'if wide else 'single'}{'-28'if '--28'in sys.argv else ''}.json"
    name.write_text(json.dumps(dict(results=results,seconds=time.monotonic()-begins),indent=2)+'\n')
if __name__=='__main__':run('--pairs' in sys.argv)
