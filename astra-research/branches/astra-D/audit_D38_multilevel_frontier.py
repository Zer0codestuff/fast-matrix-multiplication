"""Finite exact comparison: paired full flags versus all two-level, or coordinate-only on p=3."""
from pathlib import Path
from itertools import permutations, product
from fractions import Fraction
import sys,json,subprocess
from sympy import Matrix,eye
from audit_D38_multilevel_outer_flags import read_atom,E,D0

def width(n,d):
 q,r=divmod(n,d)
 if d==2:return [(q,q+r,0)]
 W=[(q,q+(r==2),q+(r>0))]
 for x in range(max(1,q-2),q+1):
  for y in range(x,n//2+1):
   z=n-x-y
   if z<y or z-x>3:continue
   if (x,y,z)!=W[0]:W.append((x,y,z))
 return W

def data(p):
 C=json.loads(Path(p).read_text());D={z.get('file'):z for z in json.load(open(D0.parents[2]/'.local/ref/renew/solven.json'))['schemes'] if z.get('file')}
 O={};s=[]
 for h in C:
  K=h['source']['shape'];R=h['source']['rank'];i=h['source_id'];T=read_atom(K,D[h['source']['file']]);U=[];G=[]
  for j,d in enumerate(K):
   A=[];B={}
   for t,(m,H)in enumerate(h['complete_flags'][j]):
    mm=tuple(m)+(0,)*(2-len(m));A.append([t,*mm]);B[t]=H
   for k,x in enumerate(permutations(range(d))):
    H=eye(d)[:,list(x)];Hi=H.inv();m=[]
    for r in range(1,d):
      a,b=Hi[:r,:],H[:,:r]
      m.append(sum(1<<l for l,W in enumerate(T)if not any(a*W[j])or not any(W[(j-1)%3]*b)))
    mm=tuple(m)+(0,)*(2-len(m));A.append([-k-1,*mm]);B[-k-1]=H.tolist()
   U.append(A);G.append(B)
  O[i]=h,T,G
  s.append(' '.join(map(str,(i,R,*K))))
  for a in U:
   s.append(' '.join(map(str,[len(a),*(x for t in a for x in t)])))
 return O,'\n'.join(s)+'\n'

def replay(h,ns,ids,ws,R,A,full=True):
 z,T,G=h;_T=T;Q=z['source']['shape'];TT=[];P=[]
 for g,k in zip(G,ids,strict=True):P.append(Matrix(g[k]))
 for U in T:TT.append([P[j].inv()*U[j]*P[(j+1)%3]for j in range(3)])
 if full:
  L={}
  for U in TT:
   p=[[(k,v)for k,v in enumerate(M) if v]for M in U]
   for (a,x),(b,y),(c,z0)in product(*p):L[a,b,c]=L.get((a,b,c),0)+x*y*z0
  assert {k:v for k,v in L.items()if v}=={(i*Q[1]+j,j*Q[2]+k,k*Q[0]+i):1 for i,j,k in product(*map(range,Q))}
 C={};W=[tuple(reversed(width(n,d)[w][:d])) for n,d,w in zip(ns,Q,ws,strict=True)]
 for t in TT:
  d=[]
  for j in range(3):
   u=max(W[j][i]for i in range(Q[j])if any(t[j][i,:]))
   v=max(W[j][i]for i in range(Q[j])if any(t[(j-1)%3][:,i]))
   d.append(min(u,v))
  h=tuple(sorted(d));C[h]=C.get(h,0)+1
 contrib=[(k,v,A[k])for k,v in sorted(C.items())]
 assert sum(v*w for k,v,w in contrib)==R
 return dict(partitions=W,gauges=[[[str(v)for v in row]for row in P0.tolist()]for P0 in P],leaf_histogram=contrib,coefficient_equations=Q[0]*Q[1]*Q[1]*Q[2]*Q[0]*Q[2])

def run(p,S,name):
 O,s=data(p);N=96
 table=(E/f'E48-rank-table-{name}-adaptive-cap{N}.txt').read_text()
 A={k:int(r) for k,r in zip(((a,b,c)for a in range(1,N+1)for b in range(a,N+1)for c in range(b,N+1)),table.split(),strict=True)}
 J=json.loads((E/f'E48-gauged-outer-{name}-cap{N}.json').read_text())
 extras={tuple(x['shape']):x['gauged']for x in J['winners']}
 # Baseline reductions assume coordinatewise monotonicity of the *frozen* table.
 for a,b,c in A:
  for j in range(3):
   h=[a,b,c]
   if h[j]==N:continue
   h[j]+=1
   assert A[a,b,c]<=A[tuple(sorted(h))]
 e49=json.loads((E/f'E49-strassen-unbalanced-{name}-d10-cap{N}.json').read_text())
 for x in e49['winners']:
    k=tuple(x[:3]);extras[k]=min(x[4],extras.get(k,A[k]))
 r=subprocess.run([str(D0/'audit_D38_multilevel_frontier.run')],input=f'{N} {S} {len(O)}\n'+table+s,text=True,stdout=subprocess.PIPE,check=True)
 W=[]
 for row in r.stdout.splitlines():
   a,b,c,upper,binary,coord,q,i,x,y,z,f,w,g,v,j,u=map(int,row.split());shape=(a,b,c)
   J0=O[i];V=dict(shape=shape,frozen_table=upper,all_two_level_matching=binary,one_two_level_e48_broad=extras.get(shape,upper),at_most_gl2_coordinate=coord,old=min(binary,coord,extras.get(shape,upper)),new=q,outer=J0[0]['source'],source_id=i,ordered_shape=[x,y,z],flag_ids=[f,g,j],width_ids=[w,v,u])
   V['savings']=V['old']-q;W.append(V)
 W.sort(key=lambda t:(-t['savings'],t['shape']))
 for J in W[:20]:
   J.update(replay(O[J['source_id']],J['ordered_shape'],J['flag_ids'],J['width_ids'],J['new'],A))
 print(len(W),sum(t['savings']>0 for t in W),W[:3],flush=True)
 Path(f'audit_D38_multilevel_frontier_{name}_{S}_results.json').write_text(json.dumps(W,indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),sys.argv[3])
