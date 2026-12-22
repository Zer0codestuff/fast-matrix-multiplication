#!/usr/bin/env python3
"""Uniform unit guards for the D887 rank-one lattice and rank-two no-pole on u-v+1=0."""
import sys; sys.argv.append('--generic')
from pathlib import Path
src=Path('scout_D1195_DPS48_D887_canonical_gauge_pole.py').read_text()
exec(src[:src.index('for a in [0,2]:')])
from itertools import combinations
from sympy import Poly,QQ
B0=Poly(v0*(v0+2),v0,domain=QQ)
def global_unit(f):
   if not f:return False
   X=Poly(f,v0,domain=QQ)
   while X.degree()>0 and X.gcd(B0).degree()>0:X=X.exquo(X.gcd(B0))
   return X.degree()==0
def degree0(f):
    m0=ord0(f)
    if m0==1000000:return 1
    q=K.to_sympy(f.denom)
    n=Poly(q,t).terms()
    return n[-1][1]
def chart_regular(X):
    return [str(degree0(x))for x in X.flat if not global_unit(degree0(x))]
def unit_det(X,k):
    lo=Poly(0,v0,domain=QQ)
    for rs,cs in product(combinations(range(X.shape[0]),k),combinations(range(X.shape[1]),k)):
       q0=mat(X[np.ix_(rs,cs)]).det()
       if q0:
           p=Poly(K.to_sympy(q0.numer),v0,domain=QQ)
           d=K.to_sympy(q0.denom)
           if global_unit(d):
              lo=lo.gcd(p)
              if global_unit(lo.as_expr()):return str(lo.as_expr())
    return '!'+str(lo.as_expr())
O=[]
for a in [0,2]:
    L,R0=source(a,'L_channels'),source(a,'R_channels')
    C=[]
    for i,j in product(range(32),repeat=2):
       x=sum((z*y for z,y in zip(R0[i],L[j])),zero)
       if x:C.append((i,j,ord0(x)))
    score=[0]*32
    for _ in range(32):
       n=0
       for i,j,z in C:
          if score[j]>score[i]+z:score[j]=score[i]+z;n+=1
       if not n:break
    else:raise ValueError(('negative cycle',a))
    L1=np.array([L[j]*t0**(-score[j])for j in range(32)],object).T
    R1=np.array([R0[j]*t0**score[j]for j in range(32)],object)
    h=list(mat(L1).rref()[1]);assert len(h)==4
    for _ in range(256):
       B=L1[:,h];H=np.array(mat(B).inv().to_list(),object)
       E=H@L1
       kk,i,j=min((ord0(E[i,j]),i,j)for i,j in product(range(4),range(32)))
       if kk>=0:break
       h[i]=j;assert len(set(h))==4
    else:raise ValueError('lattice pivot overrun')
    E=H@L1;Rg=R1@B
    assert min(ord0(f)for f in E.flat)>=0 and min(ord0(f)for f in Rg.flat)>=0
    br=chart_regular(E)+chart_regular(Rg)
    print(a,'rank1 bad denominators',len(br),sorted(set(br))[:5],flush=True)
    Ra0=np.array([[lead(x,0)for x in r]for r in Rg],object)
    ua=unit_det(Ra0,4)
    V=[]
    for i,j in product(range(32),repeat=2):
        f=sum((x*y for x,y in zip(Rg[i],E[:,j])),zero)
        if ord0(f)==0:
           l=lead(f,0)
           if global_unit(K.to_sympy(l.numer))and global_unit(K.to_sympy(l.denom)):V.append((i,j))
    U=[{j for i0,j in V if i0==i}|{i}for i in range(32)]
    for k in range(32):
       for i in range(32):
          if k in U[i]:U[i]|=U[k]
    groups=sorted(set(tuple(j for j in sorted(U[i])if i in U[j])for i in range(32)))
    print(a,'unit R determinant ideal',ua,'unit edge SCCs',list(map(len,groups)),flush=True)
    lattice_h=h.copy(); La=(H@L.T).T; Ra=R0@B
    S=[];Bbad=[]
    for h in range(32,48):
      X=La[N[h]:N[h+1]].T;Y=Ra[N[h]:N[h+1]]
      l=min(ord0(x)for x in X.flat);r0=min(ord0(y)for y in Y.flat)
      Bbad+=chart_regular(X)+chart_regular(Y)
      X0=np.array([[lead(x,l)for x in row]for row in X],object)
      Y0=np.array([[lead(y,r0)for y in row]for row in Y],object)
      ld=unit_det(X0,2);rd=unit_det(Y0,2)
      S.append((h,l,r0,l+r0,ld,rd))
    print(a,'rank2 bad denominators',len(Bbad),sorted(set(Bbad))[:5],'bad witness',[v for v in S if '!' in v[-1]or '!' in v[-2]],flush=True)
    O.append(dict(a=a,rank1_bad_denoms=br,lattice_pivots=lattice_h,unit_R_minor_ideal=ua,stable_edges=V,stable_components=groups,
                 rank2_bad_denoms=Bbad,rank2_scores=S))
fn=Path('verify-D1204-DPS48-D887-finite-removable-guard.json')
s=json.dumps(O,indent=2)+'\n';fn.write_text(s)
print(sha256(s.encode()).hexdigest())
