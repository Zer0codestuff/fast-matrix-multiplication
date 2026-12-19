"""Rigorous Koszul channel-rank inequalities by quotienting the fixed group A palette."""
from pathlib import Path
from itertools import combinations
from functools import lru_cache as memo
from fractions import Fraction as F
from math import comb,lcm
from collections import Counter
import json,time,sys,hashlib
from flint import fmpq,fmpq_mat,nmod_mat
from audit_E_F03_common_factor import E,D,extract
P=E/'F30-CHANNEL-LOWER-r5-codim5-inequalities.json';raw=P.read_bytes();J=json.loads(raw);S='known/section7/2x4x7-r46-perminov_ZT-b97b60c.json';T,sha=extract(S,(2,4,7));n=len(J['groups']);r=J['r'];full=(1<<n)-1
X=[]
for a,b in J['groups']:
    x=[];w=[]
    for i in [a,b]:
        A=[T[i][0].get((u,v),0)for u in range(2)for v in range(4)];v0=next(z for z in A if z);A=[F(v,v0)for v in A];x.append(A)
    assert x[0]==x[1];X.append(x[0])
def sub(mask):
    ids=[i for i in range(n)if not mask>>i&1]
    if not ids:return (),[[int(i==j)for j in range(8)]for i in range(8)],full
    A=fmpq_mat([[fmpq(str(x))for x in X[i]]for i in ids]);A,d=A.rref();H=tuple(tuple(A[i,j]for j in range(8))for i in range(d));p=[next(j for j,v in enumerate(R)if v)for R in H];J0=[]
    for a in range(8):
        if a in p:continue
        v=[fmpq(0)]*8;v[a]=fmpq(1)
        for i,k in enumerate(p):v[k]=-H[i][a]
        D=lcm(*(int(z.denominator)for z in v));J0.append([int(z*D)for z in v])
    h=sum(1<<i for i,Y in enumerate(X)if any(sum(a*b for a,b in zip(C,Y,strict=True))for C in J0));assert h&mask==h
    return tuple(tuple(str(v)for v in R)for R in H),J0,h
@memo(None)
def wedge(d,p):
    A=list(combinations(range(d),p));B={k:i for i,k in enumerate(combinations(range(d),p+1))};out=[]
    for i,R in enumerate(A):
        for j in range(d):
            if j in R:continue
            u=B[tuple(sorted((*R,j)))];sgn=(-1)**sum(x<j for x in R);out.append((u,i,j,sgn))
    return len(A),len(B),out

def koszul_core(Q0,p,prime):
    d=len(Q0);a,b,W=wedge(d,p);c=4*a;z=[0]*(2*b*c)
    for row,col,w,s in W:
        V=Q0[w]
        for i,v in enumerate(V):
            if not v:continue
            rr=2*row+i//4;cc=4*col+i%4;z[rr*c+cc]=s*v
    return nmod_mat(2*b,c,z,prime).rank()

def run():
  C={int(x):int(y)for x,y in J['constraints']};B0=C.copy();O=[];cnt=0;Ms={};t=time.time()
  for mask,old in sorted(C.items(),key=lambda z:(-int(z[0]).bit_count(),z[0])):
      H,Q0,m=sub(mask);d=len(Q0)
      if not d:continue
      # In each exterior power the full r-core is a block sum of r matrices,
      # each with 2 alternating-output and 4 alternating-input coefficient lanes.
      best=B0.get(m,0);rec=[]
      for p in range(d):
          denom=comb(d-1,p);mx=min(4*comb(d,p),2*comb(d,p+1))
          if (r*mx+denom-1)//denom<=best:continue
          q=koszul_core(Q0,p,1009);cnt+=1;v=(r*q+denom-1)//denom
          if v>best:best=v;rec=[p,q,denom,1009]
      if rec:
          B0[m]=best;O.append(dict(mask=m,was=C.get(m,0),now=best,quotient_dim=d,source_mask=mask,p=rec[0],small_rank_mod_prime=rec[1],rank_one_power=rec[2],prime=rec[3],integral_quotient_basis=Q0))
  # Recompute strengthened rows with an independent prime; only the indicated prime
  # alone is sufficient, agreement is just regression.
  for z in O:
      h=koszul_core(z['integral_quotient_basis'],z['p'],1013);assert h>=z['small_rank_mod_prime']
  M=dict(source=S,source_sha=sha,old_inequalities_sha256=hashlib.sha256(raw).hexdigest(),r=r,old=len(C),new=len(B0),constraint_updates=len(O),strict_masks=sum(v>C.get(m,0)for m,v in B0.items()),small_rank_calls=cnt,histogram=dict(Counter((z['quotient_dim'],z['was'],z['now'])for z in O)),results=O,constraints=sorted(B0.items()),seconds=time.time()-t)
  M['histogram']=[(list(k),v)for k,v in M['histogram'].items()]
  (D/'audit_D86_koszul_channel_cuts_result.json').write_text(json.dumps(M,separators=(',',':'))+'\n')
  print({k:v for k,v in M.items()if k not in ('constraints','results')},flush=True)
if __name__=='__main__':run()
