"""Independent exact ghost-derivative and deletion-rank audit of B E51 Pi-Gamma."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
from functools import lru_cache as memo
import json,sys,time
D=Path(__file__).resolve().parent
B=D.parent/'astra-B';E=D.parent/'astra-E';sys.path.insert(0,str(B));sys.path.insert(0,str(E))
from compile_E35_odd_steiner import build_map,raw_module,rebase,explicit_completion,drops,trace
from complete_fmm_crop import rows as actual_rows
from math import comb

def canon_cube(v):
 for j in range(3):
  w=v[j:]+v[:j]
  if sorted(w)==list(w)or sorted(w,reverse=True)==list(w):return 'cube',w,0
 raise AssertionError(v)
def basevars(d,K):
 L,D=d-1,d
 X=[];Z=[]
 for h in K:
  for i in range(d):
   if i==h:continue
   X.append(('edge',(h,i),0));Z.append(('column',(h,i),4))
   if (i,h)==(2,3):continue
   if i in K or i==0:
     w=(2,h,i)if i in (0,1)else(1,h,i);X.append((*canon_cube(w)[:2],0))
   else:
     X.append(('edge',(i,h),4));Z.append(('edge',(i,h),11))
  X.extend((('edge',(h,1),4),canon_cube((1,h,D)),('column',(h,0),2)));Z.append(('edge',(h,1),11))
 return X,Z
def dim(U):
 P={};ss=0
 for u in U:
   z=dict(u)
   while z:
    r=min(z);w=z[r]
    if r not in P:
      P[r]={a:b/w for a,b in z.items()};break
    for a,b in P[r].items():
      c=z.get(a,0)-w*b
      if c:z[a]=c
      else:z.pop(a,None)
   else:continue
   ss+=1
 return ss
def run_one(d,K):
 n=2*d+1;r=(n-1-len(K),n,n);M=raw_module(n,False);P,Q=rebase(n);Fill,S=explicit_completion(n,(0,))
 old=drops(d,(0,),True)
 cut={(k,w,s)for f,T in trace(M,d)for k,w,s in T if(k,w,s)not in old};V=[(k,w,s)for f,T in trace(M,d)for k,w,s in T if(k,w,s)not in old]
 idx={t:i for i,t in enumerate(V)}
 assert len(cut)==len(V)
 bad=set()
 for j in K:
   bad.update(('edge',(i,j),k)for i in range(d) if i!=j for k in (1,6))
   bad.update(('edge',(i,j),k)for i in K if i!=j for k in (4,11))
   bad.update(('column',(i,j),k)for i in range(d+1) if i!=j for k in (2,5))
   bad.update(('vert',(j,),k)for k in (1,2,4,5))
   bad.update(('boundary',(j,),k)for k in (23,27))
 bad-=old
 assert len(bad)==len(K)*(4*d+2)+2*len(K)*(len(K)-1)
 piv,sec=basevars(d,K);g0=canon_cube((1,2,d-1));g1=('edge',(2,0),4);g2=('edge',(2,0),11)
 assert len(piv)==len(set(piv))==len(K)*n-1 and len(sec)==len(set(sec))
 assert not ((set(piv)|set(sec)|{g0,g1,g2})&(bad|old))
 assert not ({g0,g1,g2}&(set(piv)|set(sec)))
 proj=(0,d,tuple(d+j for j in K))
 A1,T=build_map(n,0,S,Fill,P,Q,True,True,old,tuned=True,external=True,project=proj,row_ghost=True)
 nn=r[0]*r[1];assert A1.n-nn==len(K)*n
 R=actual_rows(A1)
 @memo(None)
 def deriv(t):
  return {i-nn:v for i,v in R(T[idx[t]]).items()if i>=nn}
 rows=[deriv(t)for t in piv]
 assert dim(rows)==len(rows)
 vv=[deriv(q)for q in (g0,g1,g2)]
 assert vv[1]==vv[2] and all(vv[0].get(i,0)+vv[1].get(i,0)==0 for i in vv[0].keys()|vv[1].keys())
 assert dim(rows+[vv[0]])==dim(rows+[vv[1]])==len(K)*n
 gamma_support=[]
 for t in (g0,g1,g2):gamma_support.append((t,[(i,str(v))for i,v in sorted(deriv(t).items())]))
 # A4 and A11 coincide as full free ghost forms, not only their ghost derivatives.
 assert R(T[idx[g1]])==R(T[idx[g2]])
 return dict(d=d,S=K,shape=r,prior_r=M.lita_odd_rank(n)-2*d*d-6*d-len(K)*(8*d+len(K))-2*comb(len(K),3),new_rank=M.lita_odd_rank(n)-2*d*d-6*d-len(K)*(8*d+len(K))-2*comb(len(K),3)-1,shared_pivots=len(piv),old_mask=len(old),C_mask=len(bad),secondaries_before=len(sec),ghost_rows=n*len(K),full_rank_both=True,displaced_pivot=g0,new_primary=g1,new_secondary=g2,derivatives=gamma_support)
def run():
 J=[]
 for d,K in [(5,(3,)),(7,(3,)),(7,(3,5)),(10,(3,4,7)),(16,(3,4,5)),(16,(3,4,5,6,7,8,9,10,11,12,13,14))]:
   t=time.perf_counter();z=run_one(d,K);J.append(z)
   print(d,K,z['new_rank'],time.perf_counter()-t,flush=True)
   Path('audit_B_E51_pi_gamma_displacement_result.json').write_text(json.dumps(J,indent=2)+'\n')
if __name__=='__main__':run()
