"""Materialize dense published Z leaves in a D51 GL(Z) adaptive recipe."""
from pathlib import Path
from collections import Counter
from fractions import Fraction as F
import json,sys,hashlib
from audit_D43_materialize_dyadic_6d_witness import D0,DB,read_atom,normal,orient,composed,save,check
from sympy import Matrix

def outer_mats(Q,file,p,G):
 G0=[None]*3
 for j,a in enumerate(p):G0[a]=Matrix(G[j])
 I=[x.inv()for x in G0];V=[]
 for U in read_atom(Q,DB[file]):
  R=[I[j]*U[j]*G0[(j+1)%3]for j in range(3)];K=[];w=F(1)
  for a,b in zip(p,p[1:]+p[:1],strict=True):
   Z=R[a]if (a+1)%3==b else R[b].T
   v,L=normal([(j,F(str(x)))for j,x in enumerate(Z)if x]);assert v;w*=v;K.append(L)
  V.append((w,tuple(K)))
 D=tuple(Q[a]for a in p);check(D,V)
 return D,V
here=Path(__file__).parent
pbase=D0.parents[2]/'.local/ref/FastMatrixMultiplication/schemes/results'
def dense(p):
 J=json.loads(p.read_bytes());T=[];Q=tuple(J['n'])
 for U in zip(*(J[k]for k in 'uvw'),strict=True):
  w=F(1);V=[]
  for j,X in enumerate(U):
   assert len(X)==Q[j]*Q[(j+1)%3]
   r,Z=normal([(k,F(v))for k,v in enumerate(X)if v]);assert r;w*=r;V.append(Z)
  assert w.denominator==1
  T.append((w,tuple(V)))
 assert len(T)==J['m'];check(Q,T)
 return Q,T
if __name__=='__main__':
 H=tuple(map(int,sys.argv[1].split(',')))
 W=next(z for z in json.loads((here/'audit_D51_integer_multilevel_retarget_cap48_result.json').read_text())['improvements']if tuple(z['shape'])==H)
 P=W['partition'];Q,T=outer_mats(W['source']['shape'],W['source']['file'],tuple(W['permutation']),W['gauges'])
 determinants=[str(Matrix(G).det())for G in W['gauges']];assert all(x in ('1','-1')for x in determinants)
 assert all(w.denominator==1 for w,V in T)
 L={};L0=[];pool=[p for b in (pbase/'ZT',pbase/'Z',pbase.parent/'known/avivorly')for p in b.glob('*.json')]
 for q,t,r in W['leaf_histogram']:
  q=tuple(q);s='x'.join(map(str,q));path=next(p for p in pool if p.name.startswith(f'{s}_m{r}_'))
  z=dense(path);assert len(z[1])==r and tuple(sorted(z[0]))==q;L[q]=z
  L0.append(dict(shape=q,rank=r,repetitions=t,file=str(path.relative_to(pbase.parent)),sha256=hashlib.sha256(path.read_bytes()).hexdigest()))
 def selector(k):return orient(L[tuple(sorted(k))],k)
 A=[];C=Counter();N=Counter()
 for s,k,r,w,V in composed(Q,T,P,selector):
  assert w.denominator==1;A.append((w,V));C[tuple(sorted(k))]+=1;N[s]+=1
 assert C=={tuple(q):r*t for q,t,r in W['leaf_histogram']};assert len(A)==W['new']
 name='x'.join(map(str,H))+f"_m{W['new']}_Z_D51-three-width"
 sha=save(here/(name+'.txt.gz'),H,len(A),A)
 O=dict(**W,determinants=determinants,source_sha=[k['sha256']for k in L0],leaf_inventory=L0,rank_exact=len(A),counts_per_outer_term=N,sha_uncompressed=sha)
 (here/(name+'-certificate.json')).write_text(json.dumps(O,indent=2)+'\n');print(name,sha,flush=True)
