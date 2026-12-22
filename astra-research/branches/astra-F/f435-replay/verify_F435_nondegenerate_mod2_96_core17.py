"""Finite exact native Z/2^96 certificates at eleven nondegenerate incidence points."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
import json
p=Path(__file__).parent
D=p/'scout_F435_nondegenerate_core17.py'
Z=globals().copy();Z['__file__']=str(D);Z['__name__']='basis'
exec(compile(D.read_text().split("if __name__=='__main__':")[0],str(D),'exec'),Z)
qf=p.parent/'f428-replay'/'scout_F428_rank17_padic_reconstruct.py'
src=qf.read_text().split('rng=random.Random(428)')[0]
src=src.replace('return dict(status=\'continued to depth without exact rational reconstruction\',level=n,rank=len(C),free=F0,forced=fixed_free)','return dict(status=\'continued to depth without exact rational reconstruction\',level=n,rank=len(C),free=F0,forced=fixed_free,raw_lift=Y,modulus=M)')
src=src.replace('assert all((u-v)%M==0 for u,v in zip(X,Z))','assert all(q2mod(u-v,M)==0 for u,v in zip(X,Z))')
src=src.replace('bit(((u-v)//M%2 for u,v in zip(X,Z)))','bit((q2mod(Fraction(u-v)/M,2) for u,v in zip(X,Z)))')
src=src.replace('assert all((u-v)%M==0 for u,v in zip(X,ra(unflatten(Y))))','assert all(q2mod(u-v,M)==0 for u,v in zip(X,ra(unflatten(Y))))')
H=Z['H'].copy();H['__file__']=str(qf);exec(compile(src,str(qf),'exec'),H)
from math import prod
B=1<<96
V=list(product(range(16),repeat=3))
I=list(range(16))
U=Z['U']
q=Z['q']
def rat_mod(w):
 w=Q(w);assert w.denominator%2
 return w.numerator*pow(w.denominator,-1,B)%B
def lift_maps(R):
 Z=[]
 for a in range(3):
  C=[]
  for i,j in product(I,repeat=2):
   x=[0]*3;x[(a+1)%3]=i;x[(a+2)%3]=j
   y=[]
   for k in I:
    x[a]=k
    y.append(R[256*x[0]+16*x[1]+x[2]])
   C.append(y)
  r=H['piv'](sum((rat_mod(v[t])%2)<<j for j,t in enumerate(U[a]))for v in C)
  assert len(r)==8
  M=H['inv']([[C[j][i]for j in r]for i in U[a]])
  L=[[sum(C[j][i]*M[k][c] for k,j in enumerate(r)) for c in range(8)]for i in I]
  assert [[sum(L[i][k]*v[U[a][k]]for k in range(8))for i in I]for v in C]==C
  Z.append(L)
 return Z
out=[]
for t,r in [(t,(1,1,1))for t in product((2,-2),repeat=3)]+[((2,2,2),(1,-1,1)),((2,2,2),(3,3,3)),((-2,2,-2),(3,1,-1))]:
 assert all(t) and all(1+x and 1+x*y for x,y in zip(t,r))
 A=Z['res'](t,r,[I]*3)
 T=[A[256*i+16*j+k]for i,j,k in product(*U)]
 Q0=H['solve_system'](q,T,stop=96)
 if Q0['status']=='exact rational':F=[[[rat_mod(w)for w in f]for f in s]for s in Q0['slots']]
 else:
  assert Q0['level']==96 and Q0['modulus']==B
  F=H['unflatten'](Q0['raw_lift'])
 for z in range(17):
  assert all(q[z][a]==sum((u%2)<<i for i,u in enumerate(F[z][a]))for a in range(3))
 LS=[[[rat_mod(x)for x in r]for r in a]for a in lift_maps(A)]
 E=[[[sum(c*d for c,d in zip(LS[a][i],s[a]))%B for i in I]for a in range(3)]for s in F]
 S=[rat_mod(z)for z in A]
 assert all(sum(prod(k[a][x[a]]for a in range(3))for k in E)%B==y for x,y in zip(V,S))
 out.append(dict(t=t,r=r,modulus=str(B),ambient=[[[str(u)for u in a]for a in z]for z in E],residual_support=[[j,str(z)]for j,z in enumerate(S)if z],checked=4096))
 print(t,r,'all 4096 native Brent identities modulo 2^96',flush=True)
(p/'verify_F435_nondegenerate_mod2_96_core17.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
