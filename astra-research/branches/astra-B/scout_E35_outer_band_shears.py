"""Reprice the same exact small outer gauge pool with/without strong incident masks."""
from pathlib import Path
from itertools import product,combinations,permutations
from collections import defaultdict
import json,time,sys
from regroup_E35_band_matched import leaves,HERE,E
sys.path.insert(0,str(E))
from E48_outer_flag_gauges import read
from five_cut_transport import ROOT
from scout_E35_unbalanced_single_outer import price
def modify(T,Q,k,a,b,s):
    prev=(k+2)%3;p=Q[(k+1)%3];m=Q[k];r=Q[prev]
    U=[]
    for O in T:
        X=list(O[k]);Y=list(O[prev])
        for i in range(p):X[b*p+i]+=s*X[a*p+i]
        for j in range(r):Y[j*m+a]-=s*Y[j*m+b]
        R=list(O);R[k]=tuple(X);R[prev]=tuple(Y);U.append(tuple(R))
    return tuple(U)
def check(T,Q):
    G=defaultdict(int);a,b,c=Q
    for O in T:
        for i,j,k in product(*(tuple((i,v)for i,v in enumerate(V)if v)for V in O)):
            G[i[0],j[0],k[0]]+=i[1]*j[1]*k[1]
    assert {q:z for q,z in G.items()if z}=={(i*b+j,j*c+k,k*a+i):1 for i,j,k in product(range(a),range(b),range(c))}
def support(T,Q):
    return tuple(tuple(tuple((i//Q[(k+1)%3],i%Q[(k+1)%3])for i,v in enumerate(V)if v)for k,V in enumerate(O))for O in T)
def widths(n,q):
    m,z=divmod(n,q)
    return [tuple(m+int(i in U)for i in range(q))for U in combinations(range(q),z)]
def run(pairs=False):
    begin=time.monotonic();L=leaves();base=dict(L)
    file='known/section4/2x3x4-r20-perminov_cr58_cn82_ZT_reduced-a9fd3b4.json'
    A=next(a for a in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if a.get('file')==file);Q=tuple(A['format'])
    T=tuple(tuple(tuple(int(v)for v in V)for V in O)for O in read(Q,A));check(T,Q)
    D0=[tuple(int(z)for z in l.split()[6:9])for l in (HERE/'B-E35-OUTER-MASK-BAND-CAP64-o5.rows').read_text().splitlines()]
    Cases={D:list(product(*(widths(n,q)for n,q in zip(D,Q,strict=True))))for D in D0}
    axes=[[(k,a,b,s)for a,b in permutations(range(q),2)for s in (-1,1)]for k,q in enumerate(Q)]
    for f in ('F03-OUTER-COMMON-GROUPING-cap64-mode1.json','F06-RAGGED-VS-PUBLISHED-HOMOGENEOUS-cap64-plus-F05.json'):
      J=json.loads((E/f).read_text())
      for U in J.get('wins',J.get('largest',[])):
        K=tuple(sorted(U['dims']));base[K]=min(base[K],U['rank'])
    for U in json.loads((HERE/'B-E35-STRONG-RAGGED-BAND-REMATCH-CAP64-broad-placements.json').read_text())['wins']:
      K=tuple(U['shape']);base[K]=min(base[K],U['rank'])
    R={D:[base[tuple(sorted(D))],base[tuple(sorted(D))],None,None]for D in D0};V=[()]+[(a,)for X in axes for a in X]
    if pairs:
      V.extend((a,b)for i,j in combinations(range(3),2)for a,b in product(axes[i],axes[j]))
    seen=set();cases=0;dual=0
    for B in V:
      O=T
      for move in B:O=modify(O,Q,*move)
      S=support(O,Q)
      if S in seen:continue
      seen.add(S);check(O,Q)
      for D,C in Cases.items():
       for W in C:
        G=[price(U,W,L)for U in S];cases+=1
        a,b=[sum(t[i]for t in G)for i in range(2)]
        if a<R[D][0]:R[D][0]=a;R[D][2]=dict(widths=W,shears=B)
        if b<R[D][1]:
          R[D][1]=b;R[D][3]=dict(widths=W,shears=B,repair=[dict(id=i,**q)for i,(a,b,q)in enumerate(G)if q])
        dual+=sum(bool(q.get('both'))for x,y,q in G)
    W=dict(source=file,one_axis_shears=True,two_axis_shears=pairs,unique_stencils=len(seen),cases=cases,dual_repair_candidates=dual,results=[dict(shape=D,old=U[0],new=U[1],old_plan=U[2],new_plan=U[3])for D,U in R.items()],seconds=time.monotonic()-begin)
    (HERE/f'B-E35-MATCHED-OUTER-SHEAR-PALETTE-{"double"if pairs else "single"}.json').write_text(json.dumps(W,indent=2)+'\n')
    print(W,flush=True)
if __name__=='__main__':run('--pairs' in sys.argv)
