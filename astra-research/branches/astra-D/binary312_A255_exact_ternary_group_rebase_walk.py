"""Explore cost-preserving/nearby strict-ternary group frames to unlock nonlocal new groups."""
from pathlib import Path
from itertools import product,combinations
from collections import defaultdict,Counter
from functools import lru_cache
import random,json,sys
import sympy as sp
from verify_tensor import read,check
from binary312_A255_exact_ternary_group_rebase import normalize,support

@lru_cache(maxsize=40000)
def frames(group,h):
 a,b=(h+1)%3,(h+2)%3;n=len(group)
 U=sp.Matrix.hstack(*(sp.Matrix(t[a])for t in group));V=sp.Matrix.hstack(*(sp.Matrix(t[b])*normalize(t[h])[1]for t in group))
 s=tuple(U.T.rref()[1]);t=tuple(V.T.rref()[1])
 if len(s)<n or len(t)<n:return ('possible rational reduction',)
 H=U.extract(s,range(n)).inv()
 E=[]
 for z in product((-1,0,1),repeat=n):
    if not any(z):continue
    q=H*sp.Matrix(z);w=U*q
    if next(c for c in w if c)<0:continue
    if any(c not in (-1,0,1)for c in w):continue
    E.append((support(w),q,tuple(int(c)for c in w)))
 E.sort(key=lambda t:(t[0],t[2]));total=0
 base=sum(support(t[a])+support(t[b])for t in group);best=base;O=[]
 for K in combinations(range(len(E)),n):
    total+=1
    if total>25000:break
    P=[E[i]for i in K];f=sum(q[0]for q in P)
    if f+n>best+3:continue
    L=sp.Matrix.hstack(*(q[1]for q in P))
    if not L.det():continue
    W=V*L.inv().T
    if any(c not in (-1,0,1)for c in W):continue
    z=f+support(W)
    if z>base+3:continue
    best=min(best,z)
    VV=[tuple(int(c)for c in x)for x in W.T.tolist()];J=[]
    for old,(_,q,u),v in zip(group,P,VV,strict=True):
       E0=[(),(),()];E0[h]=old[h];E0[a]=u;E0[b]=tuple(normalize(old[h])[1]*c for c in v);J.append(tuple(E0))
    O.append((base-z,tuple(J)))
 return tuple((gain,J)for gain,J in O if base-gain<=best+3)

def run(source,prefix,iterations,seed):
 A=json.loads(Path(source).read_text());T=tuple(tuple(tuple(x)for x in r)for r in zip(*(A[k]for k in 'uvw'),strict=True))
 def cost(S):return sum(support(v)for t in S for v in t)-2*313-63
 @lru_cache(maxsize=60000)
 def term_key(t):
    Z=[normalize(v)for v in t]
    return hash((Z[0][1]*Z[1][1]*Z[2][1],tuple(x[0]for x in Z)))
 def state(S):return sum(term_key(t)for t in S)
 def gdirs(X):return [tuple(normalize(v)[0]for v in t)for t in X]
 G0=cost(T);best=G0;T0=T;R=random.Random(seed);seen={state(T)};counts=Counter()
 def save(X,c):
    out={k:list(t)for k,t in zip('uvw',zip(*X,strict=True),strict=True)};out.update(n=A['n'],m=A['m'])
    p=Path(f'{prefix}_direct{c}.json');p.write_text(json.dumps(out,separators=(',',':'))+'\n')
    shape,terms,_,_,sha=read(p);v=check(shape,terms,'ZT');assert v['active_products']==313 and v['naive_additions_total']==c and not v['violations']
    print('IMPROVED',c,'sha',sha,'artifact',p.name,flush=True)
 for step in range(iterations):
    if step and step%150==0:T=T0
    true=cost(T);hd=state(T);tg=gdirs(T);P=[defaultdict(list)for h in range(3)]
    for i,r in enumerate(tg):
       for h,k in enumerate(r):P[h][k].append(i)
    V=[]
    for h in range(3):
       for I in P[h].values():
          if not 2<=len(I)<=5:continue
          old=tuple(T[i]for i in I);opts=frames(old,h)
          if opts==('possible rational reduction',):print('CANDIDATE RANK',h,I,flush=True);return
          for gain,J in opts:
            if gain==0 and set(gdirs(J))=={tg[i]for i in I}:continue
            if true-gain>best+10:continue
            K=hd+sum(term_key(z)-term_key(T[i])for i,z in zip(I,J,strict=True))
            if K in seen:continue
            new=gdirs(J);score=0
            for j in range(3):
               if j==h:continue
               for q in new:score+=len(P[j].get(q[j],()))
               for i in I:score-=len(P[j].get(tg[i][j],()))
            value=gain*3+score+R.random()*5
            V.append((value,gain,K,I,J))
    if not V:
       T=T0;print('dead end',step,len(seen),flush=True);break
    _,gain,K,I,J=max(V,key=lambda t:t[0]);seen.add(K);U=list(T)
    for i,z in zip(I,J,strict=True):U[i]=z
    T=tuple(U);new=cost(T)
    assert new==true-gain
    counts[new]+=1
    if new<best:best=new;T0=T;save(T,best)
    if step%25==0:print(step,'cost',new,'best',best,'visited',len(seen),'cache',frames.cache_info(),flush=True)
 print('done',best,len(seen),dict(counts),flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]))
