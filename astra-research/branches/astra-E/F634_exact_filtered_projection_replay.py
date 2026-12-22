#!/usr/bin/env python3
from pathlib import Path
from fractions import Fraction as Q
import json
import numpy as np
from F633_partial_shear_filtered_projection_screen import gets,nm,M,CAT0
from F618_general_live_state_projection_screen import Wt,wt,conv
from F620_exact_general_projection_price import add,sub,scale,nn,z,target
P=Path(__file__).parent
def replay(s,h,terms):
 K,pids,A,G=gets(s,h)
 Kg={u:i for i,u in enumerate(K)}
 J=[];D=[]
 for (r,m,w,mode),x in terms:
    key=M[tuple(m)]&nm(w)
    assert key in Kg and not key&G and r==CAT0[key][0]
    J.append(Kg[key]);D.append(r)
 V=A[:,J]
 B=wt[pids];F=np.array([v for _,v in terms]);n=len(J)
 act=np.flatnonzero(np.abs(V@F-B)<1e-8)
 piv={}
 for i in act:
     row=list(map(Q,map(int,V[i])));p=tuple(map(Q,Wt[conv(pids[i])]))
     for k in range(n):
         if row[k] and k in piv:
             d=row[k];sx,u=piv[k]
             row=[x-d*t if t else x for x,t in zip(row,sx)];p=sub(p,scale(u,d))
     if not any(row):
         assert p==(0,0);continue
     k=next(i for i,v in enumerate(row)if v);d=1/row[k];piv[k]=([d*x for x in row],scale(p,d))
     if len(piv)==n:break
 assert len(piv)==n
 x=[None]*n
 for k in reversed(range(n)):
    u,p=piv[k]
    for j in range(k+1,n):
       if u[j]:p=sub(p,scale(x[j],u[j]))
    assert nn(p);x[k]=p
 for i,v in enumerate(V):
    p=Wt[conv(pids[i])]
    for k in np.flatnonzero(v):p=sub(p,x[k])
    assert nn(p)
 val=(0,0)
 for r,u in zip(D,x):val=add(val,scale(u,r))
 assert nn(sub(val,target(s)))
 return [z(val),[(a,z(u))for (a,_),u in zip(terms,x)if u!=(0,0)]]
if __name__=='__main__':
 R=json.loads((P/'F633_FILTERED_TORUS_PROJECTION_SCOUT.json').read_text())
 O=[];F=[]
 for s,h,up,lo,U,n,p in R:
    if up<lo-1e-8:F.append([s,h,up,lo]);continue
    V=replay(s,h,U);O.append([s,h,*V])
 (P/'F634_EXACT_FILTERED_TORUS_CERTIFICATES.json').write_text(json.dumps(dict(good=O,residual=F),separators=(',',':'))+'\n')
 print('exact passes',len(O),'remaining',len(F))
