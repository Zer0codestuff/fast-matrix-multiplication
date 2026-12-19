"""Matched width-one redistribution around balanced grouped outer plans."""
from pathlib import Path
from itertools import product,combinations,permutations
from collections import defaultdict, Counter
import json,time,sys,math
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_array
from compare_E35_ragged_band_lift import e35_two
from regroup_E35_band_matched import leaves,HERE,E
from materialize_E35_staircase_holes import band_price
def price(Q,D,discount,E0,incumbent=None):
    W=[D[tuple(sorted(t))]for t in E0];sum0=sum(W);H=[];n=Q['rank']
    for i,(j,g) in enumerate(Q['groups']):
        a,b,c=j,(j+1)%3,(j+2)%3;K=tuple(sum(E0[u][t]for u in g)if t==c else max(E0[u][t]for u in g)for t in range(3));S=tuple(sorted(K));old=D.get(S,10**18);r=old;data={}
        nn=S[-1];d=nn//2
        if discount and nn%2 and S==(nn-1,nn-1,nn):
            k=K.index(nn)
            if k in (a,b):
                W0=tuple(sum(E0[u][c]for u in g if E0[u][k]<=q)for q in range(nn-1,min(E0[u][k]for u in g)-1,-1))
                if W0:
                    gain,slots=band_price(d,W0)
                    if discount==1:
                        w=W0[0];gain=2*min(w,d)+int(w>=d)
                    r=min(old,e35_two(nn)-gain)
                    if r<old:data=dict(missing_width=W0[0],missing_widths=W0,perforated_leg=2 if k==a else 1,saving=old-r)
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
def axis(Q,k,N,u=1):
    m=Q['shape'][k];a,b=divmod(N,m);W={}
    for ids in combinations(range(m),b):
        S=set(ids);V=tuple(a+int(i in S)for i in range(m));W[V]=0
        if not u:continue
        for i,j in permutations(range(m),2):
            if V[j]<=1:continue
            R=tuple(v+int(x==i)-int(x==j)for x,v in enumerate(V))
            W.setdefault(R,1)
    eye=[[(tuple(i for i in range(m)if w&1<<i))for w in G[k]]for G in Q['masks']]
    A={}
    for U,kind in W.items():
        H=tuple(min(max(U[i]for i in V),max(U[i]for i in Z))for V,Z in eye)
        if H not in A or kind<A[H][0]:A[H]=kind,U
    return [(kind,U,H)for H,(kind,U)in A.items()]
def extsets(x,Q):
    W=[axis(Q,k,n)for k,n in enumerate(x)]
    for V in product(*W):
        if sum(x[0]for x in V)<=1:yield tuple(x[1]for x in V),tuple(zip(*(x[2]for x in V),strict=True))
def run(scope=0):
    t0=time.monotonic();D=leaves();P=json.loads((E/'F03-OUTER-COMMON-GROUPING-cap64-mode1.json').read_text());S=P['sources']
    old=json.loads((HERE/'B-E35-RAGGED-BAND-LIFT-CAP64.json').read_text());target={tuple(w['shape'])for w in old['improvements']}
    known={tuple(W['shape']):W['rank']for W in json.loads((HERE/'B-E35-RAGGED-BAND-REMATCH-CAP64-broad-placements.json').read_text())['wins']}
    A=defaultdict(list);prior={};done=set()
    for P0 in (P['wins'],json.loads((E/'F06-RAGGED-VS-PUBLISHED-HOMOGENEOUS-cap64-plus-F05.json').read_text())['largest']):
        for x in P0:
            h=tuple(sorted(x['dims']));r=x['rank'];q=S[x['outer_id']]
            if scope==0 and h not in target:continue
            if scope and (max(q['shape'])>scope or max(h)>64 or min(h)<12 or r>D[h]+200):continue
            K=tuple(x['dims']),x['outer_id'];prior[h]=min(prior.get(h,D[h]),r)
            if K not in done:done.add(K);A[h].append(K)
    winners=[];cases=0;plans=0
    for z,(h,TS) in enumerate(A.items()):
        best0=best1=min(prior[h],known.get(h,D[h]));old=new=None;tc=0;mc=0
        for x,o in TS:
            Q=S[o]
            for widths,ext in extsets(x,Q):
                tc+=1;G=False
                for j,I in Q['groups']:
                    c=(j+2)%3
                    K=tuple(sum(ext[u][t]for u in I)if t==c else max(ext[u][t] for u in I)for t in range(3));b=sorted(K)
                    if b[2]%2 and b[0]==b[1]==b[2]-1 and K[c]!=b[2]:
                        k=K.index(b[2])
                        if min(ext[u][k]for u in I)<b[2]-1:G=True;break
                r=price(Q,D,1,ext,best0)
                if r is not None and r['rank']<best0:
                    assert r.get('proved_integer_objective',True);best0=r['rank'];old=(x,o,widths,r)
                    if best0<best1:best1=best0;new=old
                if not G:continue
                mc+=1;r=price(Q,D,2,ext,best1)
                if r is None or r['rank']>=best1:continue
                assert r.get('proved_integer_objective',True);best1=r['rank'];new=(x,o,widths,r)
        cases+=tc;plans+=mc
        if best1<best0:
            x,o,w,F=new
            W=dict(shape=h,ordered=x,old=best0,new=best1,outer=S[o]['file'],widths=w,groups=F['groups'],leafs=F['leafs'],optimal_packing=F.get('proved_integer_objective',True))
            winners.append(W);print('win',h,best0,best1,flush=True)
        if z%20==0:print(z,len(A),cases,plans,len(winners),round(time.monotonic()-t0,1),flush=True)
    name=HERE/'B-E35-STAIRCASE-MATCHED-WIDTH-TRANSFER-cap64.json'
    name.write_text(json.dumps(dict(scope_max_outer_axis=scope,shapes=len(A),outer_plans=len(done),extents=cases,eligible=plans,winners=winners,secs=time.monotonic()-t0),indent=2)+'\n')
    print(len(A),cases,plans,len(winners),round(time.monotonic()-t0,1),flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 0)
