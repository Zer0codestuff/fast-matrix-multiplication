"""Non-boundary rational core rank17: native lift and vertex locality diagnostics."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
import json
p=Path(__file__).parent
D=p/'scout_F435_alt_gauge_nondegenerate.py'
Z=globals().copy();Z['__file__']=str(D);Z['__name__']='basis'
exec(compile(D.read_text().split('B=[]')[0],str(D),'exec'),Z)
qf=Z['H'];SRC=Z['Z'];U=SRC['U'];q=SRC['q'];I=tuple(range(16));IN=[I]*3
def mapR(R):
 M=[]
 for a in range(3):
  C=[]
  for i,j in product(I,repeat=2):
   x=[0]*3;x[(a+1)%3]=i;x[(a+2)%3]=j;s0=[]
   for g in I:
    x[a]=g;s0.append(R[256*x[0]+16*x[1]+x[2]])
   C.append(s0)
  J=qf['piv'](sum((Q(s[k]).numerator%2)<<j for j,k in enumerate(U[a]))for s in C)
  assert len(J)==8
  J0=qf['inv']([[C[j][i]for j in J]for i in U[a]])
  V=[[sum(C[j][i]*J0[k][c] for k,j in enumerate(J)) for c in range(8)]for i in I]
  assert [[sum(V[i][k]*s[U[a][k]]for k in range(8))for i in I]for s in C]==C
  M.append(V)
 return M
def norm(a):
 z=next(x for x in a if x)
 return tuple(Q(x,z)for x in a),z
def pt(t,r):
 A=SRC['res'](t,r,IN)
 X=[A[256*u+16*v+w]for u,v,w in product(*U)]
 H=qf['solve_system'](q,X,forced_free={63,303,307,311},stop=180)
 if H['status']!='exact rational':return H,None,None
 L=mapR(A)
 W=[[[sum(c*d for c,d in zip(row,s[a]))for row in L[a]]for a in range(3)]for s in H['slots']]
 assert [sum(a[0][i]*a[1][j]*a[2][k]for a in W)for i,j,k in product(I,repeat=3)]==A
 return H,W,A
center=(2,2,2)
r0=(1,1,1)
H,A,R=pt(center,r0)
assert A
print('center max numerator and denominator',max(abs(v.numerator)for s in A for a in s for v in a), max(v.denominator for s in A for a in s for v in a),flush=True)
rows=[dict(t=center,r=r0,W=A)]
for a in range(3):
 for x,y in [(4,1),(-2,1),(2,3),(2,-1),(0,1)]:
  t=list(center);r=list(r0);t[a]=x;r[a]=y
  H,V,R=pt(t,r)
  if V:
   afar=(a+1)%3
   dep=[i for i in range(17)if norm(A[i][afar])[0]!=norm(V[i][afar])[0]]
   ds=sorted({v.denominator for s in V for b in s for v in b})
   print(t,r,'all 4096 exact','remote rays depend indices',dep,'denominators',ds,flush=True)
   rows.append(dict(t=t,r=r,W=V))
  else:print(t,r,H['status'],H['level'],flush=True)
(p/'scout_F436_formal_6axis_locality.json').write_text(json.dumps(rows,default=str,separators=(',',':'))+'\n')
