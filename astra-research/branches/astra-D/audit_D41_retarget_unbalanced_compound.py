"""One-axis exact full-flag retarget of the corresponding frozen best two-level E50 witnesses."""
from pathlib import Path
from itertools import product,combinations_with_replacement,permutations
from functools import lru_cache as memo
from fractions import Fraction
from sympy import Matrix,eye
import numpy as np
import sys,json,time
from audit_D38_multilevel_outer_flags import read_atom,E,D0

def run(files,mode='expanded_astra',d=5):
 t=time.perf_counter();N=96
 exact=json.loads((E/'E48-exact-outer-rational-gauge-masks.json').read_text())
 D={z.get('file'):z for z in json.load(open(D0.parents[2]/'.local/ref/renew/solven.json'))['schemes'] if z.get('file')}
 source={q['source_id']:q for p in files for q in json.loads(Path(p).read_text())}
 raw=(E/f'E48-rank-table-{mode}-adaptive-cap{N}.txt').read_text()
 A=np.zeros((N+1,N+1,N+1),dtype=np.int32)
 for (a,b,c),r in zip(((a,b,c)for a in range(1,N+1)for b in range(a,N+1)for c in range(b,N+1)),map(int,raw.split()),strict=True):A[a,b,c]=r
 E49={tuple(z[:3]):z[4]for z in json.loads((E/f'E49-strassen-unbalanced-{mode}-d10-cap{N}.json').read_text())['winners']}
 E48={tuple(z['shape']):z['gauged']for z in json.loads((E/f'E48-gauged-outer-{mode}-cap{N}.json').read_text())['winners']}
 for k,u in list(E48.items())+list(E49.items()):A[k]=min(u,A[k])
 expect={(a,b,c):int(A[a,b,c])for a in range(1,N+1)for b in range(a,N+1)for c in range(b,N+1)}
 Y=np.arange(N+1);B,C,F=np.meshgrid(Y,Y,Y,indexing='ij')
 mx=np.maximum(np.maximum(B,C),F);mn=np.minimum(np.minimum(B,C),F);md=B+C+F-mx-mn
 A=A[mn,md,mx]
 J=json.loads((E/f'E50-all-unbalanced-outer-{mode}-d5-cap{N}.json').read_text())
 eligible=[z for z in J['winners']if z['source_id']in source]
 @memo(None)
 def coordinate_types(i,j):
    spec=exact[i]['source'];Q=spec['shape'];T=read_atom(Q,D[spec['file']]);r=spec['rank']
    d=Q[j];out=[]
    for p in permutations(range(d)):
        inv={k:h for h,k in enumerate(p)};V=[]
        for U in T:
           a=min(inv[k]for k in range(d)if any(U[j][k,:]))
           b=min(inv[k]for k in range(d)if any(U[(j-1)%3][:,k]))
           V.append(max(a,b))
        out.append(tuple(V))
    return np.array(sorted(set(out)),dtype=np.uint8)
 @memo(None)
 def data(i,j,n):
    k=source[i];P=k['source']['shape'][j];r=k['source']['rank']
    if P<3:return None
    F0=k['complete_flags'][j];K=np.array([[sum((m>>t)&1 for m in M)for t in range(r)]for M,g in F0],dtype=np.uint8)
    q=n//P;W=[]
    for a in range(max(1,q-d),q+1):
       for H in combinations_with_replacement(range(a,a+d+1),P-1):
          h=(a,*H)
          if sum(h)==n and len(set(h))>=3:W.append(tuple(reversed(h)))
    if not W:return None
    X=np.array(W,dtype=np.uint8)[:,K].reshape(-1,r)
    U,ix=np.unique(X,axis=0,return_index=True)
    C=np.unique(np.array(W,dtype=np.uint8)[:,coordinate_types(i,j)].reshape(-1,r),axis=0)
    return U,ix,W,C
 def deep(z,j,P,flag,trial,expected):
   i=z['source_id'];s=exact[i]['source'];Q=s['shape'];k=s['rank'];T=read_atom(Q,D[s['file']])
   pi=z['permutation']
   G=[];P0=[]
   for l,b in enumerate(pi):
     if l==j:V=Matrix(source[i]['complete_flags'][b][flag][1]);p=P
     else:
       r=z['large_counts'][l];f=z['flags'][l];p=(z['large_widths'][l],)*r + (z['small_widths'][l],)*(Q[b]-r)
       V=eye(Q[b])if not r else Matrix(exact[i]['flags'][b][r][f][1])
     assert sum(p)==z['shape'][l] and V.det()
     G.append(V);P0.append(p)
   Y=[None]*3
   for l,b in enumerate(pi):Y[b]=G[l]
   Z=[tuple(Y[h].inv()*U[h]*Y[(h+1)%3]for h in range(3))for U in T]
   H={};count=0
   for U in Z:
      UU=[U[a]if (a+1)%3==b else U[b].T for a,b in zip(pi,pi[1:]+pi[:1],strict=True)];l=[]
      for h,a in enumerate(pi):
       u=max(P0[h][k0]for k0 in range(Q[a])if any(UU[h][k0,:]))
       v=max(P0[h][k0]for k0 in range(Q[a])if any(UU[(h-1)%3][:,k0]))
       l.append(min(u,v))
      shape=tuple(sorted(l));H[shape]=H.get(shape,0)+1;count+=expect[shape]
   assert count==expected,(count,expected,z,j,P)
   X={}
   for U in Z:
     for (i,u),(j,v),(k,w)in product(*[[(p,r)for p,r in enumerate(V)if r]for V in U]):
        X[i,j,k]=X.get((i,j,k),0)+u*v*w
   assert {k:v for k,v in X.items()if v}=={(i*Q[1]+j,j*Q[2]+k,k*Q[0]+i):1 for i,j,k in product(*map(range,Q))}
   return dict(partitions=P0,axis_gauges=[[[str(x)for x in r]for r in U.tolist()]for U in G],inner_rank_source='frozen E50 input cap96 incl E48, E49: '+mode,leaf_histogram=[(l,v,expect[l])for l,v in sorted(H.items())],outer_all_coefficients=np.prod(Q,dtype=int).item()**2)
 W=[];ct=0
 for z in eligible:
   i=z['source_id'];k=exact[i]['source']['rank'];pi=z['permutation'];C0=[]
   for j,b in enumerate(pi):
      r=z['large_counts'][j];f=z['flags'][j];m=exact[i]['flags'][b][r][f][0]if r else (1<<k)-1
      C0.append(np.array([z['small_widths'][j] if m>>x&1 else z['large_widths'][j] for x in range(k)]))
   assert int(A[tuple(C0)].sum())==z['gauged']
   for j,b in enumerate(pi):
      Q=data(i,b,z['shape'][j])
      if Q is None:continue
      U,ix,V,C=Q;rng=[l for l in range(3)if l!=j];X=A[:,C0[rng[0]],C0[rng[1]]]
      val=X[U,np.arange(k)[None,:]].sum(axis=1);w=int(val.argmin());bnd=int(val[w]);base=min(z['gauged'],E49.get(tuple(z['shape']),z['gauged']));ct+=len(U)
      if bnd>=base:continue
      coord=int(X[C,np.arange(k)[None,:]].sum(axis=1).min())
      ind=int(ix[w]);flag=ind%len(source[i]['complete_flags'][b]);P=V[ind//len(source[i]['complete_flags'][b])]
      W.append(dict(shape=z['shape'],old=base,new=bnd,savings=base-bnd,coordinate_same_width_class=coord,strict_gauge_gain=min(coord,base)-bnd,source_id=i,permutation=pi,old_allocation=z,varied_axis=j,new_widths=P,flag=flag));W[-1].update(deep(z,j,P,flag,U[w],bnd))
 W.sort(key=lambda t:(-t['savings'],t['shape']))
 for x in W[:8]:print(x,flush=True)
 O=dict(exact_model=f'one axis retarget of E50 {mode} winner; width spread≤{d}; other two axes held literal',source_ids=sorted(source),E50_candidate_shapes=len(eligible),configurations=ct,winners=W,seconds=time.perf_counter()-t)
 print({k:v if k!='winners'else len(v)for k,v in O.items()},flush=True)
 Path('audit_D41_retarget_unbalanced_'+mode+'_d'+str(d)+'_s'+'-'.join(map(str,sorted(source)))+'_result.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':run(sys.argv[2:],sys.argv[1])
