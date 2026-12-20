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

import subprocess
seen=[set() for _ in range(nr)]
def setconstraint(R,a):
 if a in seen[R] or any(v&a==v for v in seen[R]):return
 seen[R].add(a)
for nm,sg,a in sorted(W,key=lambda z:(z[-1].bit_count(),z)):
 for R in range(nr):
  if regime_support(R,nm,sg):setconstraint(R,a)
def solve(R,k):
 st=subprocess.run([str(P/'strassen_nested_five_parameter_hitting.run')],input=' '.join(map(str,(k,*seen[R])))+'\n',text=True,check=True,capture_output=True)
 u,d,n,v=map(int,st.stdout.split())
 print('  exact hitting decision',R,u,'vertices',d.bit_count(),'clauses',n,'nodes',v,flush=True)
 return d if u else None
k=int(sys.argv[2]) if len(sys.argv)>2 else 15
known=[None]*nr;bad=set()
base16=json.load(open(P/'strassen_nested_five_parameter_closure_regime_verify_458plus180_m0.json'))['regime_minima']
prev=[int(r[1]) for r in base16]
def of16(R):return sum(int((R//3**j)%3!=0)<<j for j in range(4))
proved={R for R in range(nr) if prev[of16(R)]>k}
print('already rigorously closed by coarser parity',len(proved),flush=True)
for z in range(int(sys.argv[1]) if len(sys.argv)>1 else 120):
 D=None
 for R in range(nr):
  if R in proved or R in bad:continue
  if known[R] is None:
   print('trying phase',R,'elapsed progress',z,flush=True)
   D=solve(R,k)
   if D is None:proved.add(R);continue
   assert D.bit_count()<=k and all(D&v for v in seen[R]);known[R]=D
  else:D=known[R]
  break
 if D is None:break
 if z%3==0:print(z,'resolved',len(proved),'stalled',len(bad),'target',k+1,'regime',R,'hitting',list(bits(D)),'extra',len(extra),flush=True)
 a=proof(D,R)
 if a is None:
  print('no additional certificate in regime',R,'with avoided set',list(bits(D)),flush=True);bad.add(R)
  continue
 new=(*a['target'],a['support']);assert new not in W
 W[new]=a;extra.append(a)
 for R0 in range(nr):
  if regime_support(R0,*a['target']):
   setconstraint(R0,a['support'])
   if known[R0] is not None and not known[R0]&a['support']:known[R0]=None;bad.discard(R0)
 if z%4==0:N.write_text(json.dumps({'extra':extra},indent=1)+'\n')
N.write_text(json.dumps({'extra':extra,'target':k+1,'tested_closed_regimes':sorted(proved),'stalled_regimes':sorted(bad)},indent=1)+'\n')
print('SAT exploratory target',k+1,'closed',len(proved),'stalled',len(bad),'extra',len(extra),flush=True)
