from pathlib import Path
import contextlib,io,sys
# Import the exact pinned reconstruction helpers without running their default scouting loop.
p=Path(__file__).parent
root=p.parent/'f428-replay'
a=(root/'scout_F428_rank17_padic_reconstruct.py').read_text().split('rng=random.Random(428)')[0]
# Parent helper uses p relative to helper path.
here=__file__
exec(compile(a,str(root/'scout_F428_rank17_padic_reconstruct.py'),'exec'),globals()|{'__file__':str(root/'scout_F428_rank17_padic_reconstruct.py')}) if False else None
E0=globals().copy();E0['__file__']=str(root/'scout_F428_rank17_padic_reconstruct.py')
exec(compile(a,str(root/'scout_F428_rank17_padic_reconstruct.py'),'exec'),E0)
from itertools import product
from math import prod
from fractions import Fraction
from hashlib import sha256
import json
D=p.parent.parent/'astra-D'/'verify-D956-DPS48-exterior-exceptional-divisor.json'
raw=D.read_bytes();assert sha256(raw).hexdigest()=='8b1eb952b655421c83ba79f5eb67e2a111d8a43edaade6c5b4f636ebf9011458'
D=json.loads(raw)
X=[d['slot_limits'] for d in D['axes']]
U=E0['U'];R0=E0['R0'];q=E0['J']['binary_slot_factors'];solver=E0['solve_system']
def poly(c,r):return sum(Fraction(v)*r**i for i,v in enumerate(c))
P=set((4*i+j,4*j+k,4*k+i)for i,j,k in product(range(4),repeat=3))
Y=[]
for t in product((1,-1),repeat=3):
 W=[[[poly(c,r)/poly(s['den'],r) for c in s['num']]for s in X[a]]for a,r in enumerate(t)]
 assert all(len(s)==16 and sum(s[5*j]for j in range(4))==1 and all(v.denominator==1 for v in s)for a in W for s in a)
 R=[]
 for u,v,w in product(range(16),repeat=3):
  i,l=divmod(u,4);k,n=divmod(v,4);m,j=divmod(w,4)
  R.append(int((u,v,w)in P)-sum(int(W[0][q0][4*i+j]*W[1][q0][4*k+l]*W[2][q0][4*m+n])for q0 in range(32)))
 assert [v%2 for v in R]==[v%2 for v in R0]
 C=[R[256*i+16*j+k]for i,j,k in product(*U)]
 H=solver(q,C,stop=48)
 print(t,sum(v!=0 for v in R),{j:v for j,v in H.items()if j!='slots'},flush=True)
 O={'slopes':t,'result':H,'nonzero_residual':[[k,v]for k,v in enumerate(R)if v]}
 if H['status']=='exact rational':
  A=H['slots'];L=E0['maps'](R)
  assert L
  B0=[[[sum(Fraction(g)*x for g,x in zip(row,s[a]))for row in L[a]]for a in range(3)]for s in A]
  assert [sum(prod(s[a][t[a]]for a in range(3))for s in B0)for t in product(range(16),repeat=3)]==R
  O['ambient_slots']=B0
  O['all_whole_atoms_integral']=all(prod(u).denominator==1 for s in B0 for u in product(*s))
  print('eq',t,O['all_whole_atoms_integral'],flush=True)
 Y.append(O)
(p/'scout_F432_eight_integral_exceptional_cores.json').write_text(json.dumps(Y,indent=2,default=str)+'\n')
