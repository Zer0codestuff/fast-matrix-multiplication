#!/usr/bin/env python3
"""Public-integer comparison: ordinary closure and explicitly bounded adaptive controls."""
from square import *
from adaptive_control import pareto,role,widths
import operator,itertools

def adaptive_table(C,data,targets):
 cap=36
 price=np.zeros((cap+1,)*3,dtype=np.int32)
 for k in C:
    for t in set(itertools.permutations(k)):price[t]=C[k]
 out={n:dict(n=n,start=C[(n,)*3],best=C[(n,)*3],recipe=None,active_outers=0,all_profiles=0,frontier_profiles=0,explicit_cost_evaluations=0)for n in targets}
 for r in data:
    s=r['format']
    if max(s)>4 or r['rank']>49 or min(s)<2:continue
    try:T=parse(r)
    except (ValueError,AssertionError,IndexError):continue
    if T is None:continue
    for n in targets:
      M=[];P=[];Q=out[n];v0=1;v1=1
      for a,d in enumerate(s):
        W=np.array([v for v in widths(n,d)if max(s)<=3 or len(set(v))<=2],dtype=np.int16)
        p,q=role(T,a)
        E=np.minimum((W[:,None,:]*p[None,:,:]).max(axis=2),(W[:,None,:]*q[None,:,:]).max(axis=2))
        v0*=len(W);e,w=pareto(E,W);v1*=len(w);M.append(e);P.append(w)
      Q['active_outers']+=1;Q['all_profiles']+=v0;Q['frontier_profiles']+=v1
      A,B,G=M
      # Search using two levels of monotone lower bounds to avoid forming
      # the full 3D product of menus, with no change to the tested domain.
      a0,b0,g0=(x.min(axis=0)for x in M)
      for i,a in enumerate(A):
        t=Q['best']
        if price[a,b0,g0].sum()>=t:continue
        L=np.where(price[a[None,:],B,g0[None,:]].sum(axis=-1)<t)[0]
        if not len(L):continue
        z=price[a[None,None,:],B[L,None,:],G[None,:,:]].sum(axis=-1)
        Q['explicit_cost_evaluations']+=z.size
        ix=int(z.argmin())
        k=int(z.flat[ix])
        if k<t:
          j,h=divmod(ix,len(G));j=L[j]
          Q['best']=k;Q['recipe']=dict(outer_file=r['file'],outer_shape=s,widths=[P[0][i].tolist(),P[1][j].tolist(),P[2][h].tolist()],
              child_widths=list(zip(A[i].tolist(),B[j].tolist(),G[h].tolist())))
          print('improved comparator',n,k,r['file'],flush=True)
    print('outer',r['file'],[(n,out[n]['best'])for n in targets],flush=True)
 return out

def main():
 data=load();targets=[12,16,20,24]
 out={}
 for cap in (24,28,32,36):
    C,K=prior(cap,data)
    out[cap]={n:dict(prior=C[(n,)*3],recipe=K[(n,)*3])for n in targets}
    print('cap',cap,out[cap],flush=True)
 W=adaptive_table(C,data,targets)
 P=H/'square-comparison.json'
 P.write_text(json.dumps(dict(catalogue_sha256=sh(CAT),ordinary_CATALOG_Z=out,adaptive=W,
    ordinary_scope='catalogued Z (noncommutative) and classical seeds, every axis permutation/sum/product/crop; public only',
    adaptive_scope='above closed prices at cap36; all exact catalogue outer schemes with 2<=each side<=4 and r<=49 with readable factors; all positive width partitions for outer max<=3, and all two-level widths (including uniform widths) for outer max=4; one stage'),
    indent=2)+'\n')
 print(P,sh(P),flush=True)
if __name__=='__main__':main()
