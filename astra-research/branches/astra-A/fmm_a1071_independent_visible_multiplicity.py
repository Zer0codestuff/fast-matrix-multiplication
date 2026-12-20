"""Direct exact physical replay of the second packet's visible counts 2 and 3."""
import json,math
from pathlib import Path
import sympy as sp
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
I=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
D={tuple(z['helpers']):z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))}
C=json.load(open('FMM-A1061-visible-exterior-branches-offset1.json'))
E=json.load(open('FMM-A1065-second-general-invisible-pencils-offset1.json'))
def key(z):return tuple(z['helpers']),tuple(z['profile']),tuple(z['visible_distribution'])
H={key(z):z for z in E if z['proof']is not None};records=[]
for z in C:
 k=key(z);h,m,v=k
 if not z['exclusion'] and k not in H:continue
 if v not in ((2,),(3,)):continue
 W=D[h];L=sp.Matrix(W['lines']);A=[sp.Matrix([F[a][i]for i in I+list(h)])for a in 'uvw'];U,V,T=[Z[:,list(Z.rref()[1])]for Z in A]
 sel=L.T.rref()[1];C0=L[list(sel),:].inv()
 N=sp.Matrix([L[j,:].tolist()[0]for j,m0 in enumerate(m)if m0]).nullspace()
 assert len(N)==1
 def M(f):return U.T*sp.diag(*(V*f))*T
 B=M(N[0]);assert B.rank()==1
 # Independence on the left side forces one's entire right ray even
 # when several products represent a single projected rank-one slice.
 C1=sp.Matrix.hstack(*B.nullspace())
 def cut(i):
   q=W['cuts'][i];w0=dict(zip(q['J'],q['y']));x=sp.Matrix([w0.get(j,0)for j in range(len(m))])
   f=C0*x[list(sel),:];assert L*f==x
   return f,x
 if v==(3,):
   assert z['exclusion']['reason']=='no-invisible-projected-rank'
   j=z['exclusion']['panel'][0]-1;indices=[j]
 else:
   assert H[k]['proof']['reason']=='quotient-pencil-flattening' and H[k]['proof']['side']==1
   indices=H[k]['proof']['pair']
 cf=[cut(i)for i in indices]
 cap=sum(m0 for j,m0 in enumerate(m)if any(x[j]for _,x in cf))+3-v[0]
 B0=[M(f)*C1 for f,_ in cf];r=max(sp.Matrix.hstack(*B0).rank(),sp.Matrix.vstack(*B0).rank())
 assert r>cap
 records.append(dict(helpers=h,profile=m,visible_distribution=v,cuts=indices,rank=r,cap=cap,verified=True))
 print(records[-1],flush=True)
assert len(records)==4
with Path('FMM-A1071-independent-visible-multiplicities.json').open('x')as f:json.dump(records,f,indent=2);f.write('\n')
print('TOTAL',len(records),flush=True)
