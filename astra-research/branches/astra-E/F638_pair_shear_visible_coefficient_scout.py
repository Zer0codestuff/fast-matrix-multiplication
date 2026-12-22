#!/usr/bin/env python3
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as Q
import contextlib,io,json
from F637_visible_coordinate_trim_and_gauged_classical import prepare,realize,trace,pack,STRASSEN,CLASSICAL,add,sub,nn,target,Wt,conv,support
P=Path(__file__).parent
def proj(x):
 j=next(z for z in x if z)
 return tuple(Q(a)/j for a in x),j
def trimrow(r,trims):
 m=trims(support(r))
 if not any(m):return None
 return tuple(tuple(Q(x)if w>>i&1 else Q(0) for i,x in enumerate(f))for f,w in zip(r,m))
def flags(r,pos):
 return pos(support(r))
def status(r,pos,trims):
 q=trims(support(r))
 return Wt[conv(pos(q))]if any(q) else (0,0)
def verify(T,vis):
 for a,b,c in vis:
  i,k=divmod(a,2);l,j=divmod(b,2);J,I=divmod(c,2)
  assert sum(u[a]*v[b]*w[c]for u,v,w in T)==int((i,k,j)==(I,l,J)),(a,b,c)
def clear(T,w):
 a,det=T
 return [tuple(tuple(Q(z,det)if j==0 else Q(z)for z in f)for j,f in enumerate(r))for r in a]
def config(t):
 return tuple(proj(f)[0]for f in t),__import__('math').prod(proj(f)[1]for f in t)
def run(s,h):
 pos,trims,vis=prepare(s,h);tar=target(s);C={}
 for masks,cfg,kind in pack:
    tt=tuple(trims(a)for a in masks)
    price=(0,0)
    for x in tt:
        if any(x):price=add(price,Wt[conv(pos(x))])
    # A two-product edit cannot reduce the cost by >=16 scaled units.
    if nn(sub(price,add(tar,(16,0)))):continue
    C.setdefault(tuple(sorted(x for x in tt if any(x))),[]).append((cfg,kind))
 probes=0;best=None
 for M,P0 in sorted(C.items(),key=lambda z0:sum(Wt[conv(pos(x))][0]+11**.5*Wt[conv(pos(x))][1] for x in z0[0])):
   for cfg,kind in P0[:5]:
    ta=clear(realize(cfg,trace(STRASSEN if kind==7 else CLASSICAL)),1)
    A=[v for t in ta if (v:=trimrow(t,trims)) is not None]
    F=[config(t)for t in A]
    TALL=(0,0)
    for t in A:TALL=add(TALL,status(t,pos,trims))
    for (i,(a,wa)),(j,(b,wb))in combinations(enumerate(F),2):
      if all(x!=y for x,y in zip(a,b)):continue
      U=A[i];V=A[j];old=add(status(U,pos,trims),status(V,pos,trims))
      basis=sub(TALL,old);probes+=1
      if nn(sub(basis,tar)):continue
      # choose a common factor at g and absorb all product weights in one changing leg.
      for g in range(3):
       if a[g]!=b[g]:continue
       k,l=[q for q in range(3)if q!=g]
       for kk,ll in ((k,l),(l,k)):
        U0=list(a);U0[kk]=tuple(wa*x for x in a[kk])
        V0=list(b);V0[kk]=tuple(wb*x for x in b[kk])
        opts={-a/b for a,b in zip(U0[kk],V0[kk])if a and b}|{b/a for a,b in zip(U0[ll],V0[ll])if a and b}
        if a[ll]==b[ll]:
           X=U0[:];X[kk]=tuple(x+y for x,y in zip(U0[kk],V0[kk]));opt=[('merge',X,[(Q(0),)*4]*3)]
        else:
           opt=[]
           for l0 in opts:
              X=U0[:];Y=V0[:];X[kk]=tuple(x+l0*y for x,y in zip(U0[kk],V0[kk]));Y[ll]=tuple(x-l0*y for x,y in zip(V0[ll],U0[ll]))
              opt.append((str(l0),X,Y))
        for l0,X,Y in opt:
           xx=trimrow(X,trims)
           yy=trimrow(Y,trims)
           z0=basis
           for r in (xx,yy):
              if r is not None:z0=add(z0,status(r,pos,trims))
           if not nn(sub(z0,tar)) and (best is None or not nn(sub(z0,best[0]))):
              T=[r for k,r in enumerate(A)if k not in (i,j)]+[r for r in (xx,yy)if r is not None]
              verify(T,vis)
              states=[pos(support(r))for r in T]
              best=(z0,cfg,kind,i,j,g,kk,ll,l0,[[list(map(str,f))for f in t]for t in T],states)
 if best:print('POS',s,h,best[:9],tar,flush=True)
 return dict(s=s,c=h,probes=probes,witness=best)
if __name__=='__main__':
 R=json.loads((P/'F634_EXACT_FILTERED_TORUS_CERTIFICATES.json').read_text())['residual']
 T=[]
 for i,(s,h,*rest)in enumerate(R):
    T.append(run(s,h))
    if i%10==0:print('progress',i,flush=True)
 (P/'F638_EXACT_VISIBLE_PAIR_SHEAR_SCOUT.json').write_text(json.dumps(T,indent=1)+'\n')
 print('done',len(T),sum(bool(q['witness'])for q in T),sum(q['probes']for q in T))
