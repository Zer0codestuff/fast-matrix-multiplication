#!/usr/bin/env python3
"""Exact rank-two restricted 16-slot core: jets or modular falsifier."""
from itertools import combinations,permutations,product
from pathlib import Path
from math import lcm,gcd
from fractions import Fraction as Q
import hashlib,json,numpy as np
from flint import fmpq_mat
from verify_D873_DPS48_full_tangent import raw,mod,rec

def main():
 T,ds,J=raw();T=T[32:];T0=T.reshape(-1)
 I=[];sg=[]
 for s in combinations(range(4),3):
  for t in combinations(range(4),3):
   for j in permutations(range(3)):
    i=s[0]*4+t[j[0]];k=s[1]*4+t[j[1]];l=s[2]*4+t[j[2]]
    I.append((i,k,l));sg.append((-1)**sum(j[a]>j[b]for a,b in combinations(range(3),2)))
 I=np.array(I,np.intp);sg=np.array(sg,np.int64)
 assert len(I)==16*6
 JJ=np.zeros((16*3*16,768),np.int64)
 for j,row in enumerate(T.reshape(48,16)):
  for k,((u,v,w),s) in enumerate(zip(I,sg)):
   JJ[16*j+k//6,16*j+u]+=s*row[v]*row[w]
   JJ[16*j+k//6,16*j+v]+=s*row[u]*row[w]
   JJ[16*j+k//6,16*j+w]+=s*row[u]*row[v]
 M=np.vstack((J[32*48:].T.astype(np.int64),JJ));assert M.shape==(4864,768)
 # Literal fixed entries in the first two factors of each term remove its reciprocal gauges.
 g=set(48*i+16*j+next(h for h in range(16)if T[i,j,h])for i in range(16)for j in range(2))
 free=[i for i in range(768)if i not in g];C=M[:,free]
 p0=1009;Z,n=mod(C%p0,p0).rref();assert n==735
 kk=[next(j for j in range(736)if Z[i,j])for i in range(n)]
 ff=[j for j in range(len(free))if j not in set(kk)]
 assert len(ff)==1;f=free[ff[0]]
 G=C[:,kk];Y,n=mod(G.T%p0,p0).rref()
 ir=[next(j for j in range(G.shape[0])if Y[i,j])for i in range(n)]
 assert n==735
 M0=G[ir];ix=[free[j]for j in kk];invs={}
 # Exact first tangent including specified derivative 1 at the sole free entry.
 def solve(rhs,d):
  vals=None;mm=1
  for p in (65521,65519,65497,65479,65449,65447,65537):
   if d%p==0:continue
   if p not in invs:
    try:invs[p]=mod(M0%p,p).inv()
    except ZeroDivisionError:continue
   Z=invs[p]*mod(np.array(rhs[ir]%p,np.int64).reshape(-1,1),p)
   rr=np.array([int(v)for v in Z.entries()],np.int64)
   E=(G@rr-np.array(rhs%p,np.int64))%p
   if np.any(E):
    jj=int(np.flatnonzero(E)[0])
    B=mod(G[jj:jj+1]%p,p)*invs[p]
    return None,dict(prime=p,row=jj,forcing_denom=d,sparse_rows=[[i,int(v)]for i,v in zip(ir,B.entries())if v],nonzero=int(E[jj]))
   if vals is None:vals=list(map(int,rr))
   else:
    m=pow(mm,-1,p);vals=[x+mm*((int(y)-x)*m%p)for x,y in zip(vals,rr)]
   mm*=p
   Q0=[rec(v,mm)for v in vals]
   if None in Q0:continue
   l=lcm(*(x.denominator for x in Q0));zz=np.array([int(l*x)for x in Q0],dtype=object)
   if int(np.max(np.abs(zz)))*int(np.max(np.abs(G)))*len(zz)+int(np.max(np.abs(rhs)))*l<2**62:
    if np.any(G@zz.astype(np.int64)-l*rhs):continue
   elif np.any(G.astype(object)@zz-l*rhs):continue
   return (zz,l*d),None
  return None,dict(status='reconstruction_incomplete',forcing_denom=d)
 v,obs=solve(-M[:,f],1);assert obs is None
 t=np.zeros(768,dtype=object);t[ix]=v[0];t[f]=v[1];assert not np.any(M@t)
 S=[(T0.astype(object),1),(t,v[1])]
 for n in range(2,15):
  keys=[(i,j,n-i-j)for i in range(n)for j in range(n-i+1) if n-i-j<n and j<n]
  den=lcm(*(S[i][1]*S[j][1]*S[k][1]for i,j,k in keys))
  nmax=max(int(np.max(np.abs(V)))for V,d in S)
  bd=nmax**3*16*max(den//(S[i][1]*S[j][1]*S[k][1])for i,j,k in keys)*len(keys)
  mode=np.int64 if bd<2**62 else object
  A=[V.reshape(16,3,16).astype(mode)for V,d in S];F=np.zeros(4096,mode);H=np.zeros((48,16),mode)
  for i,j,k in keys:
   c=den//(S[i][1]*S[j][1]*S[k][1]);a,b,d=A[i],A[j],A[k]
   F-=c*np.einsum('ti,tj,tk->ijk',a[:,0],b[:,1],d[:,2]).reshape(-1)
   P=a.reshape(48,16)[:,I[:,0]]*b.reshape(48,16)[:,I[:,1]]*d.reshape(48,16)[:,I[:,2]]*sg
   H-=c*np.sum(P.reshape(48,16,6),axis=2)
  rhs=np.r_[F,H.reshape(-1)]
  v,obs=solve(rhs,den)
  if obs is not None:break
  Q0=np.zeros(768,object);Q0[ix]=v[0];d=v[1];q=gcd(d,*Q0.tolist())
  S.append((Q0//q,d//q));print(n,'nnz',np.count_nonzero(Q0),'denom',d//q,'width',int(np.max(np.abs(Q0//q))).bit_length(),flush=True)
 doc=dict(unknowns=768,rank_subsystem=735,slot_gauges=len(g),parameter_coord=f,prime=p0,
    selected_analytical_solve_cols=ix,selected_equations=ir,obstruction=obs,
    jets=[[i,d,[(j,int(v))for j,v in enumerate(R)if v]]for i,(R,d) in enumerate(S)],
    status='positive_jets_not_rational_proof' if obs is None else 'stopped')
 out=json.dumps(doc,indent=2)+'\n';Path('verify-D896-fixed-rank-two-core-jets.json').write_text(out)
 print(hashlib.sha256(out.encode()).hexdigest(),doc['status'],len(S)-1,obs and {k:v for k,v in obs.items()if k!='sparse_rows'},flush=True)
if __name__=='__main__':main()
