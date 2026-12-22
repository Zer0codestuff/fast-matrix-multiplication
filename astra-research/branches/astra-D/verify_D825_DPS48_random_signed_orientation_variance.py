#!/usr/bin/env python3
"""Exact signed-permutation twirl of DPS48 stochastic propagation and forcing."""
from verify_D823_DPS48_stochastic_rounding_variance import *
from functools import lru_cache

N=4
def term_summaries(A,B):
 # left A has 16 coefficient entries indexed i,j, right B k,l.
 R=[]
 for i,l in product(range(4),repeat=2):
   a=b=c=Q(0)
   for j in range(4):
    a+=A[4*i+j][4*i+j]*B[4*j+l][4*j+l]
    for k in range(4):
     if j!=k:
      b+=A[4*i+j][4*i+k]*B[4*j+l][4*k+l]
      c+=A[4*i+j][4*i+j]*B[4*k+l][4*k+l]
   R.append((a/4,b/12,c/12))
 return R
def cubes(X,Y,exact=False):
 return [term_summaries(x[1] if exact else adds(copp(x[1]),x[2]),
                         y[1] if exact else adds(copp(y[1]),y[2]))for x,y in zip(X,Y)]
def eigen(c):
 a,b,d=c
 return (a+3*b,a-b,d+b,d-b)
def outer_average(V,w):
 return tuple(sum(s[k]*p for p,L in zip(w,V)for s in L)/16 for k in range(3))
def entry_averages(V,w):
 # w x fixed output block weights, varying with random external physical permutations.
 E=[]
 for r0,s0 in product(range(2),repeat=2):
  o=[Q(0)]*3
  for x in range(16):
    p,q=divmod(x,4)
    ids=[4*i+j for i,j in product(range(4),repeat=2)if int(i==p)==r0 and int(j==q)==s0]
    for cof,L in zip(w[x],V):
      if cof:
       for j in range(3):
        o[j]+=cof*sum(L[i][j]for i in ids)/(16*len(ids))
  E.append(tuple(o))
 return E
def run(A,B,C,u):
 S=cubes(A,B)
 SE=cubes(A,B,exact=True)
 SD=[[tuple(u-v for u,v in zip(a,b))for a,b in zip(U,V)]for U,V in zip(S,SE)]
 W=[c[0]for c in C];Z=zmat(48)
 for _,_,x in C:adds(Z,x)
 lam=eigen_cap(Z,u*u if u else Q(1))
 WGram=[[sum(a*b for a,b in zip(u,v))for v in W]for u in W]
 qR=eigen_cap(WGram)
 w0=[sum(W[i][t]**2 for i in range(16))for t in range(48)]
 F0=eigen(outer_average(S,[v+Z[i][i]for i,v in enumerate(w0)]))
 H0a=eigen(outer_average(S,[lam]*48))
 H0b=eigen(outer_average(SD,[qR]*48))
 H0=[v+w for v,w in zip(H0a,H0b)]
 we=[];lw=[];rs=[]
 for x,_,v in C:
   we.append([a*a+v[i][i]for i,a in enumerate(x)])
   l=eigen_cap(v,u*u if u else Q(1));lw.append([l]*48)
   d=sum(a*a for a in x);rs.append([d]*48)
 F1=list(map(eigen,entry_averages(S,we)))
 H1a=list(map(eigen,entry_averages(S,lw)))
 H1b=list(map(eigen,entry_averages(SD,rs)))
 H1=[[v+w for v,w in zip(a,b)]for a,b in zip(H1a,H1b)]
 assert min(F0)>=0 and min(H0)>=0 and all(min(row)>=0 for row in F1+H1)
 return [F0,tuple(v for row in F1 for v in row)],[H0,tuple(v for row in H1 for v in row)]
def main():
 T=load();raw=[Path(f'D818-public-accurate48-{tag}.slp').read_text()for tag in 'LRP'];D=[(16,48),(16,48),(48,16)];F0=[]
 for u in [Q(0),Q(1,1024),Q(1,256),Q(1,16)]:
    A,B,C=[vvmap(x,n,r,u)[0]for x,(n,r)in zip(raw,D)]
    assert [c[0]for c in A]==[tuple(x[0])for x in T] and [c[0]for c in B]==[tuple(x[1])for x in T]
    fs,hs=run(A,B,C,u)
    if not u:assert fs[0]==(Q(3),Q(7,3),Q(2),Q(5,3))
    for group,f0,h0 in zip(('frobenius','max-entry'),fs,hs):
      f,h=max(f0),max(h0)
      b=Q(ub(float(f)**.25))
      z=dict(u=str(u),mode=group,amplification=str(f),forcing=str(h),binary_RMS_base=str(b),
             amplification_block_eigenvalues=[str(q)for q in f0]if not u else None)
      assert b**4>f
      if f>1 and u:
         v=Q(ub((1+float(h/u**2/(f-1)))**.5))
         assert v*v>1+h/u**2/(f-1)
         z['uniform_RMS_prefactor']=str(v)
      if f==1 and u:
         z['formula_for_u']='RMS <= u*sqrt(1+'+str(h/u**2)+'*L) times product of input norms.'
      if f<1 and u:
         v=Q(ub((max(1,float(h/u**2/(1-f))))**.5));assert v*v>max(1,h/u**2/(1-f))
         z['uniform_RMS_bound_independent_of_size']=str(v)
      F0.append(z)
      print(json.dumps({k:v for k,v in z.items()if k not in ('amplification','forcing')}),flush=True)
 Path('verify-D825-DPS48-random-signed-orientation-variance.json').write_text(json.dumps(F0,indent=2)+'\n')
if __name__=='__main__':main()
