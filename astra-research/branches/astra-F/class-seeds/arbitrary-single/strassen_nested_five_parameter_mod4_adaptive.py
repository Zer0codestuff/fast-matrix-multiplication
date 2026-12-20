#!/usr/bin/env python3
"""Cut generation per odd-unit regime using single A or B supports."""
from pathlib import Path
import json,sys
P=Path(__file__).resolve().parent
S0={'__file__':str(P/'strassen_nested_five_parameter_adaptive_support_packing.py')}
exec(compile(Path(S0['__file__']).read_text().split("P0=P/'strassen_nested_five_parameter_nonlinear_support_packing_m0.json'")[0],S0['__file__'],'exec'),S0)
S=S0['S'];fmpq=S0['fmpq'];terms=S0['terms'];test=S0['test'];union=S0['union'];num=S['num'];den2=S['den2'];v2=S['v2'];zz=S['zz'];getmin=S0['getmin'];bits=S0['bits'];basis=S0['pivot_for']
base=json.load(open(P/'strassen_nested_five_parameter_adaptive_support_packing_10_m0.json'))
N=P/'strassen_nested_five_parameter_mod4_adaptive_m0.json'
prior16=json.load(open(P/'strassen_nested_five_parameter_regime_adaptive_m0.json'))
seedpole=json.load(open(P/'strassen_nested_five_parameter_mod4_poles_m0.json'))
names=S['names'][:];target=S['targets'][:];vectors=S['fixed'][:]
for i,nm in enumerate('stuw'):
 x=8*S['ctx'].gens()[i]
 for sig in (-1,1):
  T=(2*den2)//(x-sig);assert T*(x-sig)==2*den2
  q,Y=S['pack'](T);Z=Y.copy()
  for p,A in S['B'].items():
   if p in Z:S['addpoly'](Z,A,-Z[p]/A[p])
  assert not Z
  names.append((nm,2*sig));target.append(T);vectors.append(tuple(Y.get(c,zz) if c is not None else q for c in S['cols']))
nr=81
W={}
for z in base['certificates']:
 for t,L in zip(z['target_names'],z['proof_contractions']):
  a=0
  for i,j,h,c in L:
   if i>=0:a|=(1<<i)|(1<<j)
  assert a
  W.setdefault((*t,a),{'target':t,'support':a,'proof':L})
prior=json.load(N.open()) if N.exists() else {'extra':[]}
extra=prior['extra']
for z in prior16['extra']+seedpole+extra:W[(*z['target'],z['support'])]=z
labels=set(x[:2] for x in W)
assert all((c,0) in labels and ((c,1) in labels or (c,-1) in labels) for c in 'stuw')
def regime_support(R,m,sg):
 t=(R//(3**'stuw'.index(m)))%3
 return (sg!=0 and abs(sg)==1) if t==0 else (sg in (0,-2) if t==1 else sg in (0,2))
def proof(D,R):
 O=basis(D);L=[]
 for i,(nm,sg) in enumerate(names):
  if not regime_support(R,nm,sg):continue
  M=test(vectors[i],O)
  if M:
   a=union(M);assert a and not a&D
   L.append((a.bit_count(),len(M),a,i,M))
 if not L:return None
 _,_,a,i,M=min(L,key=lambda z:z[:4])
 assert all(v2(c)>=0 for c in M.values())
 assert sum((c*(num(*terms[j]) if terms[j][0]>=0 else den2) for j,c in M.items()),zz)==target[i]
 return {'support':a,'target':names[i],'proof':[[*terms[j],str(c)] for j,c in sorted(M.items())],'regime':R,'assumed_bad':D}
Z=[None]*nr
def update():
 for R in range(nr):
  if Z[R] is None:Z[R]=getmin({a for m,sg,a in W if regime_support(R,m,sg)})
bad=set()
for k in range(int(sys.argv[1]) if len(sys.argv)>1 else 120):
 update()
 d,R,D=min((Z[R][0],R,Z[R][1]) for R in range(nr) if R not in bad)
 if k%4==0:print(k,'certified',min(q[0] for q in Z),'histogram',dict(__import__('collections').Counter(q[0] for q in Z)),'selected',R,'hitting',list(bits(D)),'extra',len(extra),flush=True)
 a=proof(D,R)
 if a is None:
  print('no additional certificate in regime',R,'with avoided set',list(bits(D)),flush=True);bad.add(R)
  if len(bad)==nr:break
  continue
 new=(*a['target'],a['support']);assert new not in W
 W[new]=a;extra.append(a)
 for R0 in range(nr):
  if regime_support(R0,*a['target']) and not Z[R0][1]&a['support']:
   Z[R0]=None;bad.discard(R0)
 if k%5==0:N.write_text(json.dumps({'extra':extra},indent=1)+'\n')
update()
R0={'extra':extra,'unverified_bound':min(q[0] for q in Z),'regime_minima':[q[0] for q in Z]}
N.write_text(json.dumps(R0,indent=1)+'\n')
print('final',R0['unverified_bound'],'regimes',R0['regime_minima'],'extra',len(extra),flush=True)
