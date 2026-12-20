"""One fixed paired contact per quotient kernel, with flexible old-factor retractions."""
import collections,itertools,json,sys
s=open('fmm_a817_joint_sector_kernel_rigidity.py').read().split('V=collections.defaultdict(list);Z=collections.defaultdict(list)')[0];exec(s)
F=json.load(open('FMM-A817-joint-sector-kernel-rigidity.json'))
G=json.load(open('FMM-A799-unpeelable-small-helpers-and-contacts.json'))
H0=F['open']['4']
kn=set(tuple(tuple(x)for x in q['contact'])for q in json.load(open('FMM-A802-four-helper-fixed-contact-closed.json'))['results']if q['status']=='excluded')
kn.update(tuple(tuple(x)for x in q['contact'])for q in json.load(open('FMM-A803-four-helper-shift-contacts-result.json'))['results']if q['status']=='excluded')
def ref(W,rs,x):
 H={}
 for w,r in zip(W,rs):
  while w:
   z=w.bit_length()-1
   if z not in H:H[z]=(w,r);break
   v,z=H[z];w^=v;r^=z
 y=0
 while x:
  z=x.bit_length()-1
  if z not in H:return None
  w,r=H[z];x^=w;y^=r
 return y
def find(S,p,K):
 h=len(S);b=p['axis_sacrifice'];z=p['relation'];oldB=p['constant_b']
 if not oldB:return []
 X=[[A[k][j]for j in S]for k in range(3)];Y=[[C[k][j]for j in S]for k in range(3)]
 xsum=[[xr(X[k][j]for j in bits(E))for E in range(1<<h)]for k in range(3)]
 W=[outside_funcs(V)for V in Y];v=(1<<h)-1
 Z=du[h][frozenset(K)];j0=next(j for j in Z if (j&z).bit_count()%2)
 O={}
 for a in range(3):
  if a==b:continue
  c=3-a-b
  for m in W[c]:
   t=xsum[a][m&j0]
   U=[xsum[a][m&j]^(t if (j&z).bit_count()%2 else 0)for j in Z]
   for E in range(1<<h):
    VC=[X[c][j]for j in bits(E)]
    if not miss(VC,c):continue
    V=U+[X[a][j]for j in bits(v^E)];VV=[R(x,B[a])for x in V]
    if len(basis(V))!=len(basis(VV)):continue
    j=ref(VV,V,R(t,B[a]))
    if j is None:
     Q=sorted(set(A[a][i]for i in I))
    else:Q=[t^j]
    for x in Q:
     assert not R(x,B[a])
     if not x:continue
     k=tuple(sorted(((a,x),(b,oldB))))
     O.setdefault(k,dict(axes=[a,b,c],lambda_mask=m,C_kill=E,free=j is None))
 return [[k,v]for k,v in sorted(O.items())]
R0=[]
for P in H0:
 S=P['helpers']
 if S==[55,113,162,172]:continue
 for Q in P['profiles']:
  O=[]
  for K in Q['kernels_survive']:
   V=find(S,Q,K)
   K0=[k for k,w in V if k in kn]
   O.append(dict(kernel=K,contacts=V,known_bad=K0))
  print(S,'b',Q['axis_sacrifice'],'kernels',len(O),'yielding contacts',sum(bool(v['contacts'])for v in O),
    'already disallowed',sum(bool(v['known_bad'])for v in O),'contacts total',
    len(set(k for v in O for k,w in v['contacts'])),flush=True)
  R0.append(dict(helpers=S,mode=Q['axis_sacrifice'],kernels=O))
with open('FMM-A818-kernel-conditioned-constant-contacts.json','x')as f:
 json.dump(R0,f,indent=2);f.write('\n')
