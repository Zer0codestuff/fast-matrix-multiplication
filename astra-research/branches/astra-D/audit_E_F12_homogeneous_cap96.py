"""All prior homogeneous F03 recipes, repriced and ordinary-closed to fixed point at cap96."""
from audit_E_F03_common_factor import E,D,closure
from pathlib import Path
from collections import Counter
import json,time,hashlib
N=96;Q=[(a,b,c)for a in range(1,N+1)for b in range(a,N+1)for c in range(b,N+1)]
T0=D/'audit_E_F03_strong_ungrouped_cap96.txt';A=dict(zip(Q,map(int,T0.read_text().split()),strict=True))
T1=E/'F05-BROAD-UNGROUPED-TABLE-cap96.txt';raw=T1.read_bytes();sha=hashlib.sha256(raw).hexdigest()
for q,r in zip(Q,map(int,raw.split()),strict=True):A[q]=min(A[q],r)
for w in json.loads((D/'audit_E_F03_additional_two_width_result.json').read_text())['targets']:
 q=tuple(w['shape']);A[q]=min(A[q],w['strongest_all_two_level'])
J=json.loads((E/'F03-OUTER-COMMON-GROUPING-cap96-mode0.json').read_text());H=[]
for W in J['wins']:
 d=tuple(sorted(W['dims']));r=W['rank'];s=J['sources'][W['outer_id']];a=s['shape']
 assert all(n%t==0 for n,t in zip(W['dims'],a));q=tuple(n//t for n,t in zip(W['dims'],a));e=Counter();seen=set()
 for j,g,k0,x in W['groups']:
   assert not seen.intersection(g);seen.update(g);h=list(q);h[(j+2)%3]*=len(g);assert h==k0
   e[tuple(sorted(h))]+=1
 e[tuple(sorted(q))]+=s['rank']-len(seen);e+=Counter();H.append((d,r,e))
A=closure(A);V=A.copy();R=[];T=[(32,57,64),(32,58,64),(32,59,64),(34,49,64),(49,84,96),(50,84,96),(24,24,24),(24,24,25)];t=time.time()
for step in range(12):
 B=A.copy();U=set()
 for d,r,e in H:
  x=min(r,sum(A[h]*w for h,w in e.items()))
  if x<B[d]:B[d]=x;U.add(d)
 r=dict(round=step+1,direct=len(U),target_vals=[(q,A[q])for q in T]);print(r,flush=True);R.append(r)
 if not U:break
 A=closure(B)
else:raise RuntimeError('fixed point not reached')
p=D/'audit_E_F12_homogeneous_cap96.txt';p.write_text(' '.join(str(A[q])for q in Q)+'\n')
O=dict(scope='all 6219 recorded F03 homogeneous known-mechanism recipes closed to fixpoint on same strongest available pre-group table after F05 + independent ordinary/paired/coordinate control anchors',f05_sha256=sha,homogeneous_recipes=len(H),homogeneous_distinct_shapes=len({d for d,r,e in H}),rounds=R,secs=time.time()-t,total_homogeneous_closed_improved=sum(A[q]<V[q]for q in Q),results=[dict(shape=q,ungrouped=V[q],homogeneous=A[q])for q in T]);print({k:v for k,v in O.items()if k!='rounds'},flush=True)
(D/'audit_E_F12_homogeneous_cap96_result.json').write_text(json.dumps(O,indent=2)+'\n')
