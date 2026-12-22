"""Exact tangent pairs and minimal frozen flags at the marked rank-two DPS48 seed."""
from pathlib import Path
from itertools import product, combinations
from fractions import Fraction as Q
from hashlib import sha256
from math import prod
from collections import defaultdict
from flint import fmpq as Qf, fmpq_mat as M, fmpq_mpoly_ctx as C
import sys,json
p=Path(__file__).parent
P=p/'scout_F474_rank16_native_ranktwo_augmented.py'
H=globals().copy();H['__file__']=str(P);exec(compile(P.read_text().split('Z=[]\nfor t0')[0],str(P),'exec'),H)
D=H['H'];J=H['J'];B=H['BQ'];U=H['atoms'](B);L=H['L0'];T0=H['T0'];X=H['X'];axes=H['axes'];fidx=H['fidx']
I=D['IX']
def fq(x):return Qf(x.numerator,x.denominator)
def sq(x):return Q(int(x.numerator),int(x.denominator))
def M0(X):return M([[fq(x)for x in r]for r in X])
def get(X):return [[sq(X[i,j])for j in range(X.ncols())]for i in range(X.nrows())]
C0=C.get(('x','y'),'lex');o=C0.constant(1);x,y=C0.gens();t=(Q(-1),Q(-1))
def mm(x,y):return D['mat'](x,y)
def tr(x):return D['tp'](x)
def pol(f):
 a=C0.constant(0)
 for s in f.replace(' ','').replace('-', '+-').split('+'):
  if not s:continue
  t=C0.constant(-1 if s.startswith('-')else 1)
  for m in s.lstrip('-').split('*'):
   if m=='x':t*=x
   elif m=='y':t*=y
   elif m.startswith('x^'):t*=x**int(m[2:])
   elif m.startswith('y^'):t*=y**int(m[2:])
   else:t*=Qf(m)
  a+=t
 return a
W=[];Wd=[]
for a in range(3):
 f=D['E'][a];b=sum(f['gauge_right_idempotent'],[]);u=x-1
 G=[u*int(i%5==0)+(1-u)*z for i,z in enumerate(b)]
 K=[C0.constant(int(i%5==0))+(u-1)*z for i,z in enumerate(b)]
 A=[];Ad=[[],[]]
 for s in D['D'][a]['slot_projectors']:
  ze=[pol(z)for z in s['outer_numerator']]
  de=u*pol(s['trace_denominator'])
  if f['transpose_for_sparse']:ze=tr(ze)
  ze=mm(mm(G,ze),K)
  if f['transpose_for_sparse']:ze=tr(ze)
  c=de(-1,-1);v=[z(-1,-1)for z in ze]
  A.append([sq(q/c)for q in v])
  for k in range(2):
   h=de.derivative(k)(-1,-1)
   Ad[k].append([sq((z.derivative(k)(-1,-1)*c-q*h)/(c*c))for z,q in zip(ze,v)])
 W.append(A);Wd.append(Ad)
exact=[];dTs=[[],[]]
for i,j,k in H['IX']:
 a,l=divmod(i,4);b,n=divmod(j,4);c,w=divmod(k,4)
 arr=(4*a+w,4*b+l,4*c+n)
 exact.append(int((i,j,k)in D['N'])-sum(h[arr[0]]*s[arr[1]]*t[arr[2]]for h,s,t in zip(*W)))
 for z in range(2):dTs[z].append(-sum(h[arr[0]]*s[arr[1]]*t[arr[2]]for h,s,t in zip(W[0],Wd[1][z],W[2])))
assert exact==T0
pairranks=[]
for a in range(3):
 b,c=(a+1)%3,(a+2)%3
 W0=M0([[row[b][j]*row[c][k]for row in U]for j,k in product(range(8),repeat=2)])
 pairranks.append(W0.rank())
assert pairranks==[16,16,16]
K0=[[Q(int(ix[a]==k))*prod(U[i][b][ix[b]]for b in range(3)if b!=a) for i,a,k in J]for ix in I]
K1=[]
for j,a,v in H['AA']:
 u=X[j][a]
 K1.append([sum(c*L[a][v[i][s[i]]][k]*prod(u[v[g][s[g]]]for g in range(3)if g!=i)for s,c in H['S0']for i in range(3)) if r==j and b==a else Q(0) for r,b,k in J])
KK=K0+K1
assert all(H['mod'](x)==int(y)for a,b in zip(KK,H['K'])for x,y in zip(a,b))
R=[];DD=[]
for z in range(2):
 dT=dTs[z];dL=[]
 for b in range(3):
  F=M0([[T0[i]for i in l]for l in fidx[b]])
  DF=M0([[dT[i]for i in l]for l in fidx[b]])
  FX=M0([[T0[i]for i in fidx[b][j]]for j in axes[b]])
  DFX=M0([[dT[i]for i in fidx[b][j]]for j in axes[b]])
  dL.append(get((DF-M0(L[b])*DFX)*FX.inv()))
 dX=H['native'](B,dL)
 r=[dT[256*i+16*j+k]for i,j,k in D['P0']]
 for j,a,v in H['AA']:
  u=X[j][a];du=dX[j][a]
  r.append(-sum(c*du[v[i][s[i]]]*prod(u[v[g][s[g]]]for g in range(3)if g!=i)for s,c in H['S0']for i in range(3)))
 R.append(r);DD.append(dX)
c=H['CC'];r=H['RR'];free=H['FF'];assert len(c)==351 and len(free)==1
P=M0([[KK[j][i]for i in c]for j in r])
Q0=M0([[R[0][j],R[1][j],-KK[j][free[0]]]for j in r])
V=P.solve(Q0)
sol=[[Q(int(k==2 and j in free))for j in range(352)]for k in range(3)]
for u,i in enumerate(c):
 for j in range(3):sol[j][i]=sq(V[u,j])
assert all([sum(v*x for v,x in zip(w,a))for w in KK]==rhs for a,rhs in zip(sol,R+[[Q(0)]*len(KK)]))
assert len(sol[2])==352 and sol[2][free[0]]==1
def derivative(sol,d):
 out=[]
 for j in range(16):
  v=[]
  for a in range(3):
   zz=[Q(0)]*8
   for i,(r,b,k) in enumerate(J):
    if (r,b)==(j,a):zz[k]=sol[i]
   v.append([sum(x*y for x,y in zip(z,zz))+e for z,e in zip(L[a],d[j][a])])
  out.append(v)
 return out
zero=H['native'](B,[[[Q(0)]*8 for _ in range(16)]for _ in range(3)])
VX,VY,VF=[derivative(a,b)for a,b in zip(sol,DD+[zero])]
def null(A):
 R,r=M0(A).rref();I=[next(j for j in range(R.ncols())if R[i,j])for i in range(r)]
 V=[]
 for j in range(R.ncols()):
  if j in I:continue
  x=[Q(0)]*R.ncols();x[j]=Q(1)
  for i,k in enumerate(I):x[k]=-sq(R[i,j])
  assert all(not sum(a*b for a,b in zip(u,x))for u in A)
  V.append(x)
 return V
def ext(X,N):return [sum(a*b for a,b in zip(X,n))for n in N]
ans=[]
for a in range(3):
 G=defaultdict(list)
 for i in range(16):
  n=X[i][a]
  if a==2:
   j=next(j for j,q in enumerate(n)if q)
   N=[[int(k==j0)*n[j]-int(k==j)*n[j0] for k in range(16)]for j0 in range(16)if j0!=j]
  else:
   Q0=tr(n)if a==0 else n
   Q0=[Q0[k:k+4]for k in range(0,16,4)]
   vv=null(Q0);assert len(vv)==2
   if a==0:N=[[int(k1==j0)*v[k0]for k0,k1 in product(range(4),repeat=2)]for v in vv for j0 in range(4)]
   else:N=[[int(k0==j0)*v[k1]for k0,k1 in product(range(4),repeat=2)]for v in vv for j0 in range(4)]
  u,v,w=[ext(z[i][a],N)for z in (VX,VY,VF)]
  assert any(w)
  U0,r=M0(list(zip(u,v,w))).rref()
  key=tuple(tuple(str(sq(U0[j,k]))for k in range(3))for j in range(r))
  assert all(sq(U0[j,0])-sq(U0[j,1])+15*sq(U0[j,2])==0 for j in range(r))
  G[key].append(i)
 ans.append([(k,v)for k,v in sorted(G.items())])
 print('mode',a,ans[-1],flush=True)
out=p/'verify_F481_D948_middle_exact_frozen_tangent.json'
out.write_text(json.dumps(dict(rank=351,core_opposite_pair_ranks=pairranks,free_coordinate=J[free[0]],classified_stabilization_groups=ans,reciprocal_direction=(1,-1,15),exact_solved_vectors=[list(map(str,a))for a in sol]),indent=2)+'\n')
print(sha256(out.read_bytes()).hexdigest())
