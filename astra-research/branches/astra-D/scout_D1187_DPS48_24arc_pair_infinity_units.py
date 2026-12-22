#!/usr/bin/env python3
"""Find a two-adic-unit leading pair minor near t=infinity by column balancing."""
from pathlib import Path
src=Path('scout_D1186_DPS48_24_arc_rational_pair_rank.py').read_text()
exec(src[:src.index('Z=[]')])
from flint import fmpq_mat
from itertools import combinations
def convM(a,b):
  LL=[6-(max(i for i in range(4)if np.any(P0[i,a,h]))+max(i for i in range(4)if np.any(P0[i,b,h])))for h in range(336)]
  M=np.zeros((7,4096,336),np.int64)
  for i,j in product(range(4),repeat=2):
      Q=(P0[i,a,:,:,None]*P0[j,b,:,None,:]).reshape(336,4096).T
      for d in range(7-i-j):
         js=[h for h,u in enumerate(LL)if u==d]
         if js:M[6-i-j-d,:,js]=M[6-i-j-d,:,js]+Q[:,js].T
  return M
def sel(C,p):
  M=mod(C%p,p)
  V,r=M.rref()
  cols=[next(j for j in range(len(C[0]))if V[i,j])for i in range(r)]
  assert len(cols)==r
  W,r0=mod(C[:,cols].T%p,p).rref();assert r0==r
  rows=[next(j for j in range(len(C))if W[i,j])for i in range(r)]
  assert len(rows)==r
  return rows,cols
def modbal(M,p):
  val=0;rec=[]
  for _ in range(50):
    rows,cs=sel(M[0],p)
    r=len(cs);rec.append(r)
    if r==336:return rows,val,rec
    N=list(set(range(336))-set(cs));N.sort()
    R=mod(M[0][np.ix_(rows,cs)],p).solve(mod(M[0][np.ix_(rows,N)],p))
    C=np.array(R.entries(),np.int64).reshape(r,len(N))
    for k in range(len(M)):M[k][:,N]=(M[k][:,N]-M[k][:,cs]@C)%p
    assert not np.any(M[0][:,N])
    for k in range(len(M)-1):M[k][:,N]=M[k+1][:,N]
    M[-1][:,N]=0
    val+=len(N)
  assert False
def pd(x,p):return int(x.numerator)%p*pow(int(x.denominator),-1,p)%p
def ext(Q):return np.array(Q.entries(),object).reshape(Q.nrows(),Q.ncols())
def F(X):return fmpq_mat(X.shape[0],X.shape[1],X.ravel().tolist())
O=[]
for a,b in combinations(range(3),2):
 M=convM(a,b)
 p=2
 rows,val,rec=modbal(M%p,p)
 print(a,b,'modular leading order',val,rec,flush=True)
 X=[F(s[rows]) for s in M]
 H=[];ok=True
 for _ in range(50):
    R=ext(X[0]);RR=np.array([pd(x,p)for x in R.ravel()],np.int64).reshape(336,336)
    r0,C=sel(RR,p);nn=sorted(set(range(336))-set(C));r=len(C)
    H.append(r)
    if r==336:break
    Y=F(R[np.ix_(r0,C)]).solve(F(R[np.ix_(r0,nn)]))
    if F(R[:,C])*Y!=F(R[:,nn]):
       ok=False;break
    NX=[]
    for U in X:
      Z=ext(U)
      V=ext(F(Z[:,nn])-F(Z[:,C])*Y)
      NX.append(V)
    assert all(not x for x in NX[0].ravel())
    NX=NX[1:]+[np.zeros((336,len(nn)),np.int64)]
    X=[F(np.column_stack([ext(U)[:,C],V]))for U,V in zip(X,NX)]
 print(a,b,'exact leading steps',H,ok,flush=True)
 O.append(dict(modes=(a,b),prime=p,rows=rows,leading_order=val,modulo_ranks=rec,exact_trace=H,pass_order=ok and H[-1]==336))
s=json.dumps(O,indent=2)+'\n';Path('scout-D1187-DPS48-24arc-pair-infinity-units.json').write_text(s)
print(sha256(s.encode()).hexdigest())
