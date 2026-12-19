"""Repack exact existing outer coalitions after a certified row-band leaf discount."""
from pathlib import Path
from itertools import product,combinations
from collections import defaultdict, Counter
import json,time,sys,math
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_array
from compare_E35_ragged_band_lift import e35_two
HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E'

def leaves():
    n=96
    D={X:int(r)for X,r in zip(((a,b,c)for a in range(1,n+1)for b in range(a,n+1)for c in range(b,n+1)),(E/'E48-rank-table-expanded_astra-adaptive-cap96.txt').read_text().split(),strict=True)}
    for path in (E/'F05-BROAD-UNGROUPED-TABLE-cap96.txt',HERE.parent/'astra-D'/'audit_E_F12_homogeneous_cap96.txt'):
        for h,x in zip(((a,b,c)for a in range(1,n+1)for b in range(a,n+1)for c in range(b,n+1)),path.read_text().split(),strict=True):
            D[h]=min(D[h],int(x))
    for nm in ['E48-gauged-outer-expanded_astra-cap96.json','E49-strassen-unbalanced-expanded_astra-d10-cap96.json','E50-all-unbalanced-outer-expanded_astra-d5-cap96.json']:
        for W in json.loads((E/nm).read_text())['winners']:
            h,r=(tuple(W['shape']),W['gauged'])if isinstance(W,dict)else(tuple(W[:3]),W[4]);D[h]=min(D[h],r)
    for _,h,old,new in json.loads((HERE/'B-E51-COUPLED-AXCH-CLOSURE-cap64-wide-final.json').read_text())['results']:
        h=tuple(h);D[h]=min(D[h],new)
    return D

def local(x,Q,D,discount,highs=None,override=None,incumbent=None):
    p=tuple(Q['shape']);m,r=zip(*(divmod(x_i,q)for x_i,q in zip(x,p,strict=True)));M=[(1<<l)-1 for l in r] if highs is None else highs
    E0=override if override is not None else [tuple(m[k]+int(bool(V[k][0]&M[k])and bool(V[k][1]&M[k]))for k in range(3))for V in Q['masks']]
    W=[D[tuple(sorted(t))]for t in E0];sum0=sum(W);H=[];n=Q['rank']
    for i,(j,g) in enumerate(Q['groups']):
        a,b,c=j,(j+1)%3,(j+2)%3;K=tuple(sum(E0[u][t]for u in g)if t==c else max(E0[u][t]for u in g)for t in range(3));S=tuple(sorted(K));old=D.get(S,10**18);r=old;data={}
        nn=S[-1];d=nn//2
        if discount and nn%2 and S==(nn-1,nn-1,nn):
            k=K.index(nn)
            if k in (a,b):
                absent=[u for u in g if E0[u][k]<nn];w=sum(E0[u][c]for u in absent)
                if w:
                    r=min(old,e35_two(nn)-(d*w if discount==2 else 2*min(w,d)+int(w>=d)))
                    if r<old:data=dict(missing_width=w,perforated_leg=2 if k==a else 1,saving=old-r)
        saving=sum(W[u]for u in g)-r
        if saving>0:H.append((i,j,g,K,r,saving,data))
    if not H:return dict(rank=sum0,objective_aux=0,groups=[],leafs=E0)
    if incumbent is not None and sum0-sum(u[5]for u in H)>=incumbent:return None
    ra=[];co=[]
    for i,h in enumerate(H):
        for u in h[2]:ra.append(u);co.append(i)
    A=coo_array((np.ones(len(ra)),(np.array(ra,dtype=np.int32),np.array(co,dtype=np.int32))),shape=(n,len(H))).tocsc()
    obj=np.array([-u[5]for u in H],dtype=float);B=Bounds(0,1);L=LinearConstraint(A,0,1)
    K=milp(obj,integrality=np.ones(len(H)),bounds=B,constraints=L,options={'time_limit':5,'mip_rel_gap':0.0})
    assert K.x is not None
    ids=[u for u,v in enumerate(K.x)if v>=.5];U=[H[u]for u in ids];flat=[v for u in U for v in u[2]];assert len(set(flat))==len(flat)
    value=sum(u[5]for u in U);low=math.ceil(-K.mip_dual_bound-1e-8)
    return dict(rank=sum0-value,objective_aux=value,dual_bound=low,proved_integer_objective=(low==value and K.status==0),groups=U,leafs=E0)
def balanced_placing(x,Q,D):
    sectors=tuple(Q['shape']);q,r=zip(*(divmod(x_i,p)for x_i,p in zip(x,sectors,strict=True)))
    masks=[tuple(sum(1<<i for i in V)for V in combinations(range(p),l))for p,l in zip(sectors,r,strict=True)];seen=set()
    best_old=None;best_new=None;cases=0
    for M in product(*masks):
        E=tuple(tuple(q[k]+int(bool(V[k][0]&M[k])and bool(V[k][1]&M[k]))for k in range(3))for V in Q['masks'])
        if E in seen:continue
        seen.add(E);cases+=1
        A=local(x,Q,D,1,M,E,None if best_old is None else best_old[0]['rank'])
        if A is not None and (best_old is None or A['rank']<best_old[0]['rank']):best_old=(A,M)
        B=local(x,Q,D,2,M,E,None if best_new is None else best_new[0]['rank'])
        if B is not None and (best_new is None or B['rank']<best_new[0]['rank']):best_new=(B,M)
    assert best_new[0]['rank']<=best_old[0]['rank']
    return best_old,best_new,cases

def run():
    t0=time.monotonic();D=leaves();P=json.loads((E/'F03-OUTER-COMMON-GROUPING-cap64-mode1.json').read_text());S=P['sources']
    old=json.loads((HERE/'B-E35-RAGGED-BAND-LIFT-CAP64.json').read_text());target={tuple(w['shape'])for w in old['improvements']}
    R=defaultdict(list);seen=set();prior={};placements=0;wide='--placements' in sys.argv
    for p in (P['wins'],json.loads((E/'F06-RAGGED-VS-PUBLISHED-HOMOGENEOUS-cap64-plus-F05.json').read_text())['largest']):
        for x in p:
            h=tuple(sorted(x['dims']))
            if h not in target:continue
            u=(tuple(x['dims']),x['outer_id']);prior[h]=min(prior.get(h,D[h]),x['rank'])
            if u in seen:continue
            seen.add(u)
            if wide:
                (A,μ),(B,ν),n=balanced_placing(u[0],S[u[1]],D);placements+=n;A['high_masks']=μ;B['high_masks']=ν
            else:
                A=local(u[0],S[u[1]],D,1);B=local(u[0],S[u[1]],D,2)
            assert B['rank']<=A['rank'];R[h].append((u,A,B))
    V=[]
    for h,W in R.items():
        u0,A,_=min(W,key=lambda z:z[1]['rank']);u,B0,B=min(W,key=lambda z:z[2]['rank']);old_rank=min(prior[h],A['rank'])
        if B['rank']<old_rank:
            V.append(dict(shape=h,ordered=u[0],outer=S[u[1]]['file'],rank=B['rank'],old_best=old_rank,saving=old_rank-B['rank'],same_shape_old=B0['rank'],new_groups=B['groups'],leafs=B['leafs'],high_masks=B.get('high_masks'),prior_high_masks=A.get('high_masks'),optimal_packing=B['proved_integer_objective'],old_optimal_packing=A['proved_integer_objective'],prior_outer=S[u0[1]]['file']))
    V.sort(key=lambda t:(-t['saving'],t['shape']))
    J=dict(exact_decomposable_scores=True,scope='matched F05 cap96 fixedpoint and D homogeneous cap96 prior, same source group library and leaf ranks, same width choices and optimized disjoint grouping on both sides; comparator includes older one-row band; additions not compared',balanced_high_position_search=wide,unique_extent_cases=placements,target_shapes=len(target),compared_outer_recipes=len(seen),improved=len(V),wins=V,seconds=time.monotonic()-t0)
    (HERE/('B-E35-STRONG-RAGGED-BAND-REMATCH-CAP64-broad'+('-placements' if wide else '')+'.json')).write_text(json.dumps(J,indent=2)+'\n');print({k:v if k!='wins'else [(u['shape'],u['old_best'],u['rank'])for u in v[:8]]for k,v in J.items()},flush=True)
if __name__=='__main__':run()
