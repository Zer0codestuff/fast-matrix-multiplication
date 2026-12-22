"""Can one whole same-colour block of the F481 outer flags stay fixed off x*y=1?"""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
import sys,json,numpy as np
from flint import nmod_mat as M
p=Path(__file__).parent
P=p/'scout_F474_rank16_native_ranktwo_augmented.py'
H=globals().copy();H['__file__']=str(P);exec(compile(P.read_text().split('Z=[]\nfor t0')[0],str(P),'exec'),H)
p0=H['p0'];B=H['BQ'];J=H['J'];K=H['K'];T=H['X'];mod=H['mod'];L=H['L0'];t=(Q(-1),)*6
Y0=H['Y0'];CC=H['CC'];RR=H['RR'];V=H['V'];FF=H['FF'];DT=H['DT'];A0=H['H']
depth=H['depth']
def null(A):
 from flint import fmpq as Qf, fmpq_mat as Qm
 def sq(x):return Q(int(x.numerator),int(x.denominator))
 R,r=Qm([[Qf(v.numerator,v.denominator)for v in z]for z in A]).rref();I=[next(j for j in range(R.ncols())if R[i,j])for i in range(r)]
 V=[]
 for j in range(R.ncols()):
  if j in I:continue
  x=[Q(0)]*R.ncols();x[j]=Q(1)
  for i,k in enumerate(I):x[k]=-sq(R[i,j])
  assert all(not sum(a*b for a,b in zip(u,x))for u in A)
  V.append(x)
 return V
def rows(a,i):
 n=T[i][a]
 Q0=A0['tp'](n)if a==0 else n
 Q0=[Q0[k:k+4]for k in range(0,16,4)]
 vv=null(Q0);assert len(vv)==2
 if a==0:N=[[int(k1==j0)*v[k0]for k0,k1 in product(range(4),repeat=2)]for v in vv for j0 in range(4)]
 else:N=[[int(k0==j0)*v[k1]for k0,k1 in product(range(4),repeat=2)]for v in vv for j0 in range(4)]
 assert all(not sum(a*b for a,b in zip(n,r))for r in N)
 return N
def coeffs(maps, group):
 Z=[]
 for (a,i),N in group:
  for w in N:
   z=[sum(u*v for u,v in zip(w,r))for r in zip(*maps[a])]
   R=[z[k]if (j,b)==(i,a) else Q(0) for j,b,k in J]
   k0=H['H']['Piv'][i][a]
   Z.append((a,i,R,z[k0]))
 return Z
J0={0,1,4,7,8,10,11,13}
G=[[],[]]
for a,i in product(range(2),range(16)):
 G[int((i in J0)^(a==0))].append(((a,i),rows(a,i)))
def scout(t,group):
 LL,_=H['maps'](t);WW=coeffs(LL,group)
 A0=coeffs(L,group)
 c=[sum(int(DT[i])*mod(u)for i,u in enumerate(w))%p0 for a,b,w,q in A0]
 k0=next(i for i,v in enumerate(c)if v)
 ci=pow(c[k0],-1,p0)
 XI=H['target'](t,H['H']['P0'])+[Q(0)]*len(H['AA'])
 Y=Y0[:];m=p0;alive={(a,i) for a,i,z,b in WW};fail={}
 Q0=np.array([[mod(x)for x in w]for a,b,w,c in WW],dtype=np.int64)
 for n in range(1,depth+1):
  F=H['coeff'](Y)+H['minors'](H['native'](Y,[[[mod(v,m*p0)for v in r]for r in a]for a in LL]))
  y=np.array([mod((x-v)/m)for x,v in zip(XI,F)],dtype=np.int64)
  z=V@y[RR]%p0
  W=(K[:,CC]@z-y)%p0
  if np.any(W):return dict(status='Brent/minors obstruction',level=n+1,bad=int(np.count_nonzero(W)),lost=fail)
  U=np.zeros(len(J),np.int64);U[CC]=z
  a,b,w,con=WW[k0]
  q=-(sum(x*y for x,y in zip(w,Y))+con)/m
  U=(U+(mod(q)-int(Q0[k0]@U))*ci*DT)%p0
  for i,z in enumerate(U):Y[i]+=m*int(z)
  m*=p0
  for a,b,w,con in WW:
   if (a,b) not in alive:continue
   if mod(sum(x*y for x,y in zip(w,Y))+con,m):
    alive.remove((a,b));fail[str((a,b))]=n+1
  assert (WW[k0][0],WW[k0][1]) in alive or str((WW[k0][0],WW[k0][1])) in fail
  if n%4:continue
  try:vv=[H['rat'](x,m)for x in Y]
  except ValueError:continue
  if H['coeff'](vv)+H['minors'](H['native'](vv,LL))==XI:
   return dict(status='exact rational',level=n+1,lost=fail,alive=sorted(alive),slots=H['atoms'](vv),force=[WW[k0][0],WW[k0][1],k0])
 return dict(status='no recon',level=depth+1,lost=fail,alive=sorted(alive),force=[WW[k0][0],WW[k0][1],k0],raw=list(map(str,Y)),modulus=str(m))
Z=[]
if len(sys.argv)>4 and ',' in sys.argv[4]:
 xa,ya=map(Q,sys.argv[4].split(','))
 test=[(3,(Q(-1),Q(-1),xa,ya,Q(-1),Q(-1)))]
else:
 test=[]
 for axis in [3] if len(sys.argv)>3 else [3,2]:
  r=list(t)
  r[axis]=Q(sys.argv[4]) if len(sys.argv)>4 else Q(-1+2*p0)
  test.append((axis,r))
for axis,r in test:
 for j in [int(sys.argv[3])] if len(sys.argv)>3 else range(2):
  W=scout(r,G[j]);Z.append(dict(axis=axis,t=r,group=j,result=W));print(axis,j,{a:b for a,b in W.items()if a not in ('slots','raw','modulus')},flush=True)
suffix='_'+sys.argv[4].replace('/','_').replace(',','__') if len(sys.argv)>4 else ''
(p/f'scout_F484_middle_same_colour_flag_hensel_p{p0}_d{depth}{suffix}.json').write_text(json.dumps(Z,default=str,indent=2)+'\n')
