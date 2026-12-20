#!/usr/bin/env python3
from pathlib import Path
import json
P=Path(__file__).resolve().parent
S0={'__file__':str(P/'strassen_nested_five_parameter_adaptive_support_packing.py')}
exec(compile(Path(S0['__file__']).read_text().split("P0=P/'strassen_nested_five_parameter_nonlinear_support_packing_m0.json'")[0],S0['__file__'],'exec'),S0)
S=S0['S'];fmpq=S0['fmpq'];terms=S0['terms'];test=S0['test'];union=S0['union'];num=S['num'];den2=S['den2'];v2=S['v2'];zz=S['zz'];getmin=S0['getmin'];bits=S0['bits'];basis=S0['pivot_for'];ctx=S['ctx'];R=basis(0)
O=[]
for i,nm in enumerate('stuw'):
 x=8*ctx.gens()[i]
 for sig in (-1,1):
  T=(2*den2)//(x-sig);assert T*(x-sig)==2*den2
  q,W=S['pack'](T);Z=W.copy()
  for p,A in S['B'].items():
   if p in Z:S['addpoly'](Z,A,-Z[p]/A[p])
  if Z:print(nm,sig,'outside rational span');continue
  t=tuple(W.get(c,zz) if c is not None else q for c in S['cols'])
  H=test(t,R);print(nm,sig,'integral-lattice result',list(bits(union(H))) if H else H,flush=True)
  if H:
   assert sum((c*(num(*terms[j]) if terms[j][0]>=0 else den2) for j,c in H.items()),zz)==T
   O.append({'target':(nm,2*sig),'support':union(H),'proof':[[*terms[j],str(c)] for j,c in sorted(H.items())]})
print('exists',len(O))
Path(P/'strassen_nested_five_parameter_mod4_poles_m0.json').write_text(json.dumps(O,indent=1)+'\n')
