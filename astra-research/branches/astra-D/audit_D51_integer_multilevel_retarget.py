"""One-axis exact width budget on complete GL_Z paired flags, matched to uncapped two-level."""
from pathlib import Path
from itertools import permutations,product
from functools import lru_cache as memo
from fractions import Fraction
from sympy import Matrix,eye
import subprocess,json,time,sys
D0=Path(__file__).resolve().parent
from audit_D38_multilevel_outer_flags import read_atom

def run(N):
 t=time.perf_counter();P=list((a,b,c)for a in range(1,N+1)for b in range(a,N+1)for c in range(b,N+1))
 A={k:int(r)for k,r in zip(P,Path(f'audit_D51_integer-closure-two-level-cap{N}.txt').read_text().split(),strict=True)}
 R=json.loads(Path(f'audit_D51_integer_full_two_levels_cap{N}_result.json').read_text())
 D={z.get('file'):z for z in json.load(open(D0.parents[2]/'.local/ref/renew/solven.json'))['schemes']if z.get('file')}
 M={x['source_id']:x for x in json.loads(Path('audit_D51_integral_mask_tables_result.json').read_text())}
 @memo(None)
 def data(i,j,coord=False):
    k=M[i];R=k['source']['rank'];F=k['complete_flags'][j];d=k['source']['shape'][j]
    if not coord:return [[sum(bool(m&(1<<t))for m in masks)for t in range(R)]for masks,P in F]
    O=read_atom(k['source']['shape'],D[k['source']['file']]);U=set()
    for p in permutations(range(d)):
       inv={r:h for h,r in enumerate(p)};S=[]
       for Z in O:
          a=min(inv[k]for k in range(d)if any(Z[j][k,:]))
          b=min(inv[k]for k in range(d)if any(Z[(j-1)%3][:,k]))
          S.append(max(a,b))
       U.add(tuple(S))
    return list(sorted(U))
 def stage(i,j,n,r,s,t,Z):
   C=[A[tuple(sorted((w,s[a],t[a])))]for a in range(r)for w in range(1,n+1)]
   p=M[i]['source']['shape'][j]
   return ' '.join(map(str,[n,p,r,len(Z),*C,*(v for L in Z for v in L)]))
 def check(w,Q,V,G):
   i=w['source_id'];p=w['permutation'];M0=M[i]['source'];D1=M0['shape'];T=read_atom(D1,D[M0['file']]);G0=[None]*3
   for j,a in enumerate(p):G0[a]=Matrix(G[j])
   assert all(abs(q.det())==1 and all(v.q==1 for v in q)for q in G0)
   I=[G0[j].inv()for j in range(3)];C0={}
   K={};n=0
   for U in T:
      Z=[I[j]*U[j]*G0[(j+1)%3]for j in range(3)]
      for (a,x),(b,y),(c,z)in product(*[[(k,v)for k,v in enumerate(R)if v]for R in Z]):C0[a,b,c]=C0.get((a,b,c),0)+x*y*z
      X=[Z[a]if (a+1)%3==b else Z[b].T for a,b in zip(p,p[1:]+p[:1],strict=True)];H=[]
      for j,a in enumerate(p):
        u=max(V[j][b]for b in range(D1[a])if any(X[j][b,:]))
        v=max(V[j][b]for b in range(D1[a])if any(X[(j-1)%3][:,b]))
        H.append(min(u,v))
      h=tuple(sorted(H));K[h]=K.get(h,0)+1;n+=A[h]
   assert {k:v for k,v in C0.items()if v}=={(i*D1[1]+j,j*D1[2]+k,k*D1[0]+i):1 for i,j,k in product(*map(range,D1))}
   assert n==Q,(n,Q,w)
   return [(k,v,A[k])for k,v in sorted(K.items())]
 jobs=[];W=[];L0=[]
 for z in R['recipes']:
   i=z['source_id'];U=M[i];p=z['permutation'];q=z['outer_shape'];r=U['source']['rank'];V=[];G=[];S=[]
   if max(z['shape'])>N:continue
   for j,a in enumerate(p):
     c=z['large_counts'][j];m,g=U['flags'][a][c][z['flags'][j]]
     G.append([[str(v)for v in row]for row in eye(q[j]).tolist()]if not c else g)
     lo=z['small_widths'][j];hi=z['large_widths'][j]
     V.append([hi]*c+[lo]*(q[j]-c));S.append([lo if m>>x&1 else hi for x in range(r)])
   for j,b in enumerate(p):
     n=z['shape'][j];F=U['complete_flags'][b]
     if q[j]<3 or not F:continue
     k,l=[v for v in range(3)if v!=j]
     W.append((z,j,V,G,S,k,l,r))
 for begin in range(0,len(W),256):
   batch=W[begin:begin+256]
   jobs=[stage(z['source_id'],z['permutation'][j],z['shape'][j],r,S[k],S[l],data(z['source_id'],z['permutation'][j]))for z,j,V,G,S,k,l,r in batch]
   rr=subprocess.run([str(D0/'audit_D43_exact_axis_budget_dp.run')],input='\n'.join(jobs)+'\n',text=True,stdout=subprocess.PIPE,check=True)
   for (z,j,V,G,S,k,l,r),a in zip(batch,rr.stdout.splitlines(),strict=True):
     x,g,*w=map(int,a.split());P=tuple(z['shape']);base=A[P]
     if x>=base:continue
     assert len(set(w))>=3
     i=z['source_id'];b=z['permutation'][j];V=[u[:]for u in V];G=G[:]
     V[j]=w;G[j]=M[i]['complete_flags'][b][g][1]
     cfg=stage(i,b,z['shape'][j],r,S[k],S[l],data(i,b,True))
     v=int(subprocess.check_output([str(D0/'audit_D43_exact_axis_budget_dp.run')],input=cfg,text=True).split()[0])
     K=check(z,x,V,G)
     L0.append(dict(shape=z['shape'],old=base,new=x,savings=base-x,coordinate_control=min(v,base),strict_unimodular_gain=min(v,base)-x,outer_id=i,permutation=z['permutation'],source=M[i]['source'],partition=V,gauges=G,leaf_histogram=K))
 B={}
 for q in L0:
    P=tuple(q['shape'])
    if P not in B or q['new']<B[P]['new']:B[P]=q
 J=dict(cap=N,scope='matched uncapped two-level fixed-point integer catalogue/GL_Z baseline; one axis exact positive width budget and all supported integral profiles; source tensor integer proofs',recipes=len(R['recipes']),jobs=len(W),improvements=sorted(B.values(),key=lambda z:-z['savings']),seconds=time.perf_counter()-t)
 Path(f'audit_D51_integer_multilevel_retarget_cap{N}_result.json').write_text(json.dumps(J,indent=2)+'\n')
 print({k:v if k!='improvements'else len(v)for k,v in J.items()},J['improvements'][:5],flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
