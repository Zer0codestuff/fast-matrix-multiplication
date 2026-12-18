"""Finite exact addition-DAG optimization. An UNSAT excludes only this pool."""
import json,sys,time,itertools
from collections import defaultdict,Counter
from pathlib import Path
import numpy as np
from slp_tools import *
sys.path.insert(0,str(Path(__file__).absolute().parent/'_deps'))
import z3
paths={'L':'sources/201_L.slp','R':'sources/201_R.slp','Pt':'201-Pt.slp'}
def canon(w):
   w=tuple(w)
   return tuple(-a for a in w) if next((a for a in w if a),0)<0 else tuple(w)
def ints(w):
   z=[a*2 for a in w];assert all(x.denominator==1 for x in z)
   return tuple(int(x) for x in z)
def pref(g,x):
   sx=0
   for a,b in zip(g,x):
       if a and a==b:sx+=1
       elif a and b and a==-b:sx-=1
   return sx
def catalog(s):
   v,o=calc(s)
   known=set(canon(ints(x)) for x in v)
   goals=set(canon(ints(x)) for x in o)-set(canon(ints(x)) for x in v[:16])
   count=defaultdict(set)
   for g in sorted(known):
       if len([x for x in g if x])<2:continue
       for x in sorted(known):
         for t in (1,-1):
           y=canon(a-t*b for a,b in zip(g,x))
           if any(y) and y not in known:
               count[y].add(g)
   old_h=known-goals-set(canon(ints(x)) for x in v[:16])
   def score(x):
       use=count[x];goal_use=len(goals&use)
       direct=min(sum(i!=0 for i in x),8)
       return (-len(use)-goal_use,-goal_use,direct,tuple(abs(k) for k in x),x)
   cand=sorted(count,key=score)
   return v,o,goals,sorted(old_h),cand

def graph(V):
   D={x:j for j,x in enumerate(V)}
   X=defaultdict(set)
   for j,y in enumerate(V[16:],16):
       yp=np.array(y,dtype=np.int16)
       W=np.array(V,dtype=np.int16)
       r=np.concatenate([yp[None,:]-W,yp[None,:]+W]).tolist()
       for t,b in enumerate(r):
          i=t%len(V)
          d=D.get(canon(b))
          if i==j or d==j or d is None:continue
          X[j].add(tuple(sorted([i,d])))
       d=D.get(tuple(2*a for a in y))
       if d is not None:X[j].add((d,d))
   return X
def build(src,size,timeout):
   s=parse(src,16,48)
   v,o,goals,old_h,C=catalog(s)
   raw=[ints(x) for x in v[:16]]
   V=raw+sorted(goals)+old_h+C[:size];m0=16+len(goals)
   assert len(set(V))==len(V)
   X=graph(V)
   # Remove unavailable and useless optional values until stable. Keeps base IDs.
   active=set(range(len(V)))
   while True:
       Q=set()
       for j in active:
           for i,l in X.get(j,[]):
               if i in active and l in active:Q.update([i,l])
       z={j for j in active if j<m0 or (j in Q and any(i in active and l in active for i,l in X.get(j,[])))}
       if z==active:break
       active=z
   S=z3.Solver()
   S.set(timeout=timeout)
   U=[z3.Bool('sel'+str(j)) if j in active and j>=m0 else z3.BoolVal(j in active) for j in range(len(V))]
   bits=6;assert len(s['nodes'])-16<64
   D=[z3.BitVec('d'+str(j),bits) if j>=16 else z3.BitVecVal(0,bits) for j in range(len(V))]
   uses=defaultdict(list)
   num_rules=0
   for j in sorted(active):
     if j<16:continue
     q=[]
     for i,l in sorted(X.get(j,[])):
         if i not in active or l not in active:continue
         f=z3.And(U[i],U[l],z3.ULT(D[i],D[j]),z3.ULT(D[l],D[j]))
         q.append(f);num_rules+=1
         if j>=m0:f=z3.And(U[j],f)
         if i>=m0:uses[i].append(f)
         if i!=l and l>=m0:uses[l].append(f)
     S.add(z3.Implies(U[j],z3.Or(q)))
   for j in active:
     if j>=m0:S.add(z3.Implies(U[j],z3.Or(uses[j])))
   H0=len(old_h)
   S.add(z3.PbLe([(U[j],1) for j in sorted(active) if j>=m0],H0-1))
   print('BEGIN',src,size,len(active),num_rules,H0-1,flush=True)
   t=time.monotonic();state=S.check();print('END',state,S.reason_unknown(),time.monotonic()-t,flush=True)
   O=dict(source=src,subset=size,active=len(active),rules=num_rules,status=str(state),timeout_ms=timeout,
          baseline=sum(info(s).values()),helper_budget=H0-1,reason_unknown=S.reason_unknown())
   if state==z3.sat:
        M=S.model();chosen=[i for i in sorted(active) if z3.is_true(M.eval(U[i],model_completion=True))]
        depth={i:M.eval(D[i],model_completion=True).as_long() for i in chosen}
        nv=[('in',i,0) for i in range(16)];birth={i:i for i in range(16)}
        for j in sorted((i for i in chosen if i>=16),key=lambda j:depth[j]):
          candidates=[(a,b) for a,b in sorted(X[j]) if a in birth and b in birth and depth[a]<depth[j] and depth[b]<depth[j]]
          a,b=candidates[0];y=V[j];u,w=V[a],V[b]
          options=[]
          for sign1,sign2 in itertools.product((1,-1),repeat=2):
              if tuple(sign1*c+sign2*d for c,d in zip(u,w))==y:options.append(('add',(birth[a],F(sign1)),(birth[b],F(sign2))))
          if not options:
              assert a==b and tuple(F(c,2) for c in u)==y
              options=[('sca',birth[a],F(1,2))]
          nv.append(options[0]);birth[j]=len(nv)-1
        ids={x:i for i,x in enumerate(V)}
        out=[(birth[ids[canon(ints(x))]],F(1 if canon(ints(x))==ints(x) else -1)) for x in o]
        ns=dict(nin=16,nodes=nv,outputs=out)
        assert calc(ns)[1]==o and sum(info(ns).values())<sum(info(s).values())
        O['found']=info(ns)
        Path('sat-better-'+which+'.slp').write_text(fmt(ns))
   Path(f'sat-repair-{which}-{size}.json').write_text(json.dumps(O,indent=2)+'\n')
which=sys.argv[1] if len(sys.argv)>1 else 'Pt'
build(paths[which],int(sys.argv[2]) if len(sys.argv)>2 else 160,int(sys.argv[3]) if len(sys.argv)>3 else 35000)
