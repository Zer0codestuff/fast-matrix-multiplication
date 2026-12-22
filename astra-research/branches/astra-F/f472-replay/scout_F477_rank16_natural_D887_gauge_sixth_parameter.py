"""Use the exact natural five-parameter D887 section to seed all-six rational lifting."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from math import prod
from hashlib import sha256
from flint import fmpq as Qf,fmpq_mat as M
import json
p=Path(__file__).parent
P=p/'scout_F474_rank16_native_ranktwo_augmented.py'
H=globals().copy();H['__file__']=str(P);exec(compile(P.read_text().split('Z=[]\nfor t0')[0],str(P),'exec'),H)
P=p.parent.parent/'astra-D'/'verify-D887-DPS48-five-parameter-splice.json'
raw=P.read_bytes();D=json.loads(raw)
Q0=H['H'];J=H['J'];pv=Q0['Piv'];FF=H['FF'];Bfix=H['BQ'];axes=H['axes'];p0=H['p0']
# Channels are local; each map in mode a multiplies left at a and right at a+1.
sz=D['channels_per_slot']
start=[0]
for q in sz:start.append(start[-1]+q)
def d887_params(t):
 x,y,z,w,v,h=t
 a=y/(y-1)
 b=h/(h-1)
 return [(a*(1-1/x)-1,-a*(1+1/x)/2),(-z-1,Q(0)),(b*(1-v)-1,-b*(1+v)/2)]
def tape(t):
 L=[];R=[]
 for a,(u,v)in enumerate(d887_params(t)):
  S=D['local_vertex_tapes'][a];g=int(S['scale']);den=g*sum(c*u**k*v**l for (k,l),c in D['denominators'][a])
  def vec(s):
   J0=[Q(0)]*(4*start[-1])
   for (k,l),Z in S[s]:
    h=u**k*v**l/den
    for i,c in Z:J0[i]+=c*h
   return [[J0[4*i+k]for k in range(4)]for i in range(start[-1])]
  L.append(vec('L_channels'));R.append(vec('R_channels'))
 return [[[sum(L[a][k][i]*R[(a+1)%3][k][j]for k in range(start[b],start[b+1]))for i,j in product(range(4),repeat=2)]for a in range(3)]for b in range(48)]
def proj(t):
 Z=[]
 for a,(x,y) in enumerate(zip(t[::2],t[1::2])):
  f=Q0['E'][a];b=sum(f['gauge_right_idempotent'],[]);u=x-1
  G=[u*(i%5==0)+(1-u)*z for i,z in enumerate(b)]
  H=[Q(i%5==0)+(u-1)*z for i,z in enumerate(b)]
  W=[]
  for s in Q0['D'][a]['slot_projectors']:
   q=u*Q0['pp'](s['trace_denominator'],x,y)
   z=[Q0['pp'](g,x,y)for g in s['outer_numerator']]
   if f['transpose_for_sparse']:z=Q0['tp'](z)
   z=Q0['mat'](Q0['mat'](G,z),H)
   if f['transpose_for_sparse']:z=Q0['tp'](z)
   W.append([w/q for w in z])
  Z.append(W)
 return Z
def M0(x):return M(4,4,[Qf(v.numerator,v.denominator)for v in x])
def s0(v):return Q(int(v.numerator),int(v.denominator))
def iso(A,B):
 if A==B:return [Q(i%5==0)for i in range(16)]
 Z=[]
 for U,V in zip(A,B):
  for i,j in product(range(4),repeat=2):
   Z.append([Qf(u.numerator,u.denominator)for a,k in product(range(4),repeat=2)for u in [(U[4*k+j]if a==i else Q(0))-(V[4*i+a]if k==j else Q(0))]])
 W,r=M(Z).rref();assert r==15,r
 I=[next(j for j in range(16)if W[i,j])for i in range(15)];k=next(j for j in range(16)if j not in I)
 G=[Q(0)]*16;G[k]=Q(1)
 for i,j in enumerate(I):G[j]=-s0(W[i,k])
 assert M0(G).det()
 return G
def frame(t):
 t0=tuple(t[:3])+(1/t[2],)+tuple(t[4:])
 W=tape(t0);Z=proj(t0);G=[]
 for a in range(3):
  B=[Q0['mat'](Q0['mat'](s[a],s[(a+1)%3]),s[(a+2)%3])for s in W[:32]]
  G.append(iso(B,Z[a]))
 H=[list(map(s0,M0(g).inv().entries()))for g in G]
 U=[[[Q(v)for v in Q0['mat'](Q0['mat'](G[a],s[a]),H[(a+1)%3])]for a in range(3)]for s in W[32:]]
 S=[[[s[a][j]for j in axes[a]]for a in range(3)]for s in U]
 for z,(u,v) in zip(S,pv):
  h0,h1=z[0][u],z[1][v]
  assert Q0['mod'](h0) and Q0['mod'](h1)
  z[0]=[x/h0 for x in z[0]];z[1]=[x/h1 for x in z[1]];z[2]=[x*h0*h1 for x in z[2]]
 ref=[S[i][a][k]for i,a,k in J]
 assert Q0['coeff'](ref)==Q0['target'](t0)
 return ref
O=[]
for i in [(0,0,0,0,0,0),(1,0,0,0,0,0),(0,0,0,1,0,0),(0,0,2,1,0,0),(1,1,1,1,1,1),(1,2,3,4,5,6)]:
 t=tuple(Q(-1+2*p0*u)for u in i)
 fre=frame(t);print(i,'reference free',[(j,str(fre[j]))for j in FF],flush=True)
 j,S=H['hit'](t,fre)
 print(i,'six-axis gauge probe',j,flush=True)
 O.append(dict(u=i,t=t,probe=j,slots=S))
(p/f'scout_F477_natural_D887_gauge_p{p0}.json').write_text(json.dumps(O,default=str,separators=(',',':'))+'\n')
