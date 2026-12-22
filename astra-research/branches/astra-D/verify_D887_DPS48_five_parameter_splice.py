#!/usr/bin/env python3
"""Prove five independent physical-vertex parameters by exact row-span contraction."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product,combinations
from math import lcm
import numpy as np
from sympy import Matrix
from flint import fmpz_mat,nmod_mat
import json,hashlib
from verify_D823_DPS48_stochastic_rounding_variance import load
from replay_D881_surface_and_arithmetic import csum

def saved(Z):
 return [[list(k),[[i,int(v)]for i,v in enumerate(x.reshape(-1))if v]]for k,x in sorted(Z.items())]
def SHA(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def M0(x):return Matrix(4,4,[Q(u)for u in x])
def sparse(Y):
 return {tuple(k):L for k,L in Y}
def main():
 P=['verify-D883-DPS48-fixed-V-explicit-rational-surface.json','verify-D858-fixed-output-dps-jets.json','verify-D881-DPS48-fixed-U-rational-surface.json']
 T=[[M0(v)for v in t]for t in load()]
 C=[json.loads(Path(p).read_bytes())for p in P]
 Den=[];F=[]
 for a,z in enumerate(C):
  if a==1:
   d={(0,0):1,(1,0):1};X={}
   j0=0;j1=1
   U=Matrix(48,32,[q for row in T for j in (0,1) for q in row[j]])
   H1=Matrix.zeros(48,32);H2=H1.copy()
   for k,H in enumerate([H1,H2]):
    for i,c in z['jet_coefficients'][k]['entries']:H[i//32,i%32]=c if i%32<16 else Q(c,4)
   for k,Z in enumerate([U,U+H1,H1+H2]):
    V=[[M0(Z[i,j*16:j*16+16]) for i in range(48)]for j in range(2)]
    X[k,0]=dict(zip((j0,j1),V))
  else:
   d={tuple(k):int(c) for k,c in z['denominator']}
   sc=z.get('numerator_integer_scale',4);s=z['working_order'];X={}
   for k,L in z['numerator']:
    R=[0]*1536
    for i,c in L:R[i]=Q(c,sc)
    X[tuple(k)]={s[u]:[M0(R[32*i+16*u:32*i+16*u+16])for i in range(48)]for u in range(2)}
  Den.append(d);F.append(X)
  assert all(F[a][0,0][j]==[Z[j]for Z in T]for j in F[a][0,0])
 r=[1+(i>=32)for i in range(48)]
 I=[];J=[];L0=[];R0=[]
 for a in range(3):
  Ii=[];Jj=[];LL=[];RR=[]
  for i,q in enumerate(T):
   M=q[a];rr=r[i]
   assert M.rank()==rr
   ii=next(list(h)for h in combinations(range(4),rr)if M[list(h),:].rank()==rr)
   R=M[ii,:]
   jj=next(list(h)for h in combinations(range(4),rr)if R[:,list(h)].rank()==rr)
   L=M[:,jj]*R[:,jj].inv()
   assert L*R==M
   Ii.append(ii);Jj.append(jj);LL.append(L);RR.append(R)
  I.append(Ii);J.append(Jj);L0.append(LL);R0.append(RR)
 Irep=[(t,u,v,w)for t,rr in enumerate(r)for u,v,w in product(range(rr),repeat=3)]
 m=[]
 local=[]
 tape=[]
 for a in range(3):
  b=(a-1)%3
  IL=[R0[a][i][:,J[a][i]].inv() for i in range(48)]
  IR=[L0[b][i][I[b][i],:].inv() for i in range(48)]
  L={};R={}
  for k,VS in F[a].items():
   Ly=[];Ry=[]
   for i in range(48):
    U=VS[a][i];V=VS[b][i]
    l=U[:,J[a][i]]*IL[i]
    w=IR[i]*V[I[b][i],:]
    assert l*R0[a][i]==U and L0[b][i]*w==V
    Ly.append(l);Ry.append(w)
   L[k]=Ly;R[k]=Ry
  assert L[0,0]==L0[a] and R[0,0]==R0[b]
  ll=lcm(*(Q(v).denominator for W in L.values()for H in W for v in H))
  rr=lcm(*(Q(v).denominator for W in R.values()for H in W for v in H))
  g=lcm(ll,rr)
  La={k:np.array([[int(v*g)for v in row]for H in z for row in H.T.tolist()],np.int64)for k,z in L.items()}
  Ra={k:np.array([[int(v*g)for v in row]for H in z for row in H.tolist()],np.int64)for k,z in R.items()}
  B={};D2=csum(Den[a],Den[a]);dpos=4*np.eye(4,dtype=np.int64).reshape(-1)//4
  pre=np.cumsum([0]+r)[:-1]
  assert len(Irep)==160
  # s_0 is the inner U channel, s_1 inner V, s_2 inner W.
  il=[pre[h[0]]+h[1+a]for h in Irep];ir=[pre[h[0]]+h[1+b]for h in Irep]
  bb=int(np.max(np.abs(list(La.values()))))*int(np.max(np.abs(list(Ra.values()))))*len(La)*len(Ra)
  assert bb<2**62
  for (i,j),M in La.items():
   for (k,l),N in Ra.items():
    c=(i+k,j+l)
    if c not in B:B[c]=np.zeros((16,161),np.int64)
    B[c][:,:160]+=(M[il,:,None]*N[ir,None,:]).reshape(160,16).T
  for k in set(B)|set(D2):
   if k not in B:B[k]=np.zeros((16,161),np.int64)
   B[k][:,160]=dpos*D2.get(k,0)*g*g*(-1 if a==2 else 1)
  keys=sorted(B);M=np.vstack([B[k]for k in keys]);prime=1009
  A=nmod_mat(161,len(M),(M.T%prime).reshape(-1).tolist(),prime)
  Z,rank=A.rref();idx=[next(j for j in range(len(M))if Z[i,j])for i in range(rank)]
  basis=M[idx];f=fmpz_mat(*basis.shape,basis.reshape(-1).tolist())
  N,nu=f.nullspace();assert nu==161-rank
  X=fmpz_mat(*M.shape,M.reshape(-1).tolist())
  assert (X*N).is_zero()
  tape.append(dict(vertex=a,L_channels=saved(La),R_channels=saved(Ra),scale=g,monomial_keys=keys,selected_rows=idx,rank=rank))
  print('vertex',a,'rank',rank,'scale',g,'monomials',len(keys),'max',int(np.max(np.abs(M))),flush=True)
  m.append(basis);local.append([len(keys),rank])
 mx=[int(np.max(np.abs(X)))for X in m]
 ceiling=161*mx[0]*mx[1]*mx[2];assert ceiling<2**62
 count=0
 for a in m[0]:
  for b in m[1]:
   R=m[2]@(a*b)
   assert not any(R)
   count+=len(R)
 q={'source_pins':[(p,SHA(p))for p in P],'local_monomial_count_and_exact_row_rank':local,
    'rank_one_slot_channels':32,'rank_two_slot_channels':128,'channels_per_slot':r,'last_channel_subtracts_target':True,
    'exact_compressed_coefficient_checks':count,
    'tensor_coefficients_covered':4096*np.prod([h[0]for h in local]).item(),'integer_absolute_bound':ceiling,
    'local_vertex_tapes':tape,'denominators':[[[list(k),v]for k,v in D.items()]for D in Den]}
 st=json.dumps(q,indent=2)+'\n';Path('verify-D887-DPS48-five-parameter-splice.json').write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest(),{k:v for k,v in q.items()if k not in ('local_vertex_tapes','channels_per_slot')})
if __name__=='__main__':main()
