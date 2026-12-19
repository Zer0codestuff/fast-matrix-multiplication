"""One-axis complete integer width allocations with nested paired support flags, alternating exact updates."""
from pathlib import Path
from itertools import product
from functools import lru_cache as memo
from fractions import Fraction
from sympy import Matrix,eye
import sys,json,time,subprocess
import numpy as np
from audit_D38_multilevel_outer_flags import read_atom,E,D0

def run(GOALS):
 t=time.perf_counter();N=96;mode='expanded_astra';F96=[(a,b,c)for a in range(1,N+1)for b in range(a,N+1)for c in range(b,N+1)]
 A={k:int(r)for k,r in zip(F96,(E/f'E48-rank-table-{mode}-adaptive-cap{N}.txt').read_text().split(),strict=True)}
 J0A={}
 for file in [f'E48-gauged-outer-{mode}-cap{N}.json',f'E49-strassen-unbalanced-{mode}-d10-cap{N}.json',f'E50-all-unbalanced-outer-{mode}-d5-cap{N}.json']:
    for x in json.loads((E/file).read_text())['winners']:
       k,v=(tuple(x['shape']),x['gauged'])if isinstance(x,dict)else(tuple(x[:3]),x[4]);A[k]=min(A[k],v)
       if file.startswith('E50'):J0A[k]=x
 raw=''.join(f'{a} {b} {c} {v} 1\n'for (a,b,c),v in A.items())
 C=subprocess.run([str(D0/'audit_E_close.run'),'96','pad','allranks'],input=raw,text=True,stdout=subprocess.PIPE,check=True)
 A={tuple(r[:3]):r[3]for r in json.loads(C.stdout)}
 lookup=lambda a,b,c:A[tuple(sorted((a,b,c)))]
 X=json.loads((E/'E48-exact-outer-rational-gauge-masks.json').read_text())
 D={z.get('file'):z for z in json.load(open(D0.parents[2]/'.local/ref/renew/solven.json'))['schemes']if z.get('file')}
 M={U['source_id']:U for p in ['audit_D38_multilevel_outer_flags_full_p3_results.json','audit_D38_multilevel_outer_flags_p4_p6_fast_result.json','audit_D38_multilevel_outer_flags_source12_result.json'] for U in json.loads(Path(p).read_text())}
 C0={};two={tuple(x['shape']):x for x in json.loads(Path('audit_D41_all_two_level_widths_targets_result.json').read_text())}
 for p in [Path('audit_D41_retarget_baseline_expanded_p3_d5_result.json'),Path('audit_D41_retarget_unbalanced_expanded_astra_d5_s12-14-19-20_result.json')]:
    for J in json.loads(p.read_text())['winners']:
       C0.setdefault(tuple(J['shape']),[]).append(J)
 @memo(None)
 def data(i,j):
    k=M[i];R=k['source']['rank'];F=k['complete_flags'][j]
    return [[sum(bool(m&(1<<t))for m in masks)for t in range(R)]for masks,P in F]
 def deep(i,pi,P,G,V):
   Z=X[i]['source'];Q=Z['shape'];T=read_atom(Q,D[Z['file']]);U=[None]*3
   for j,b in enumerate(pi):U[b]=Matrix(G[j])
   T0=[tuple(U[h].inv()*ZZ[h]*U[(h+1)%3]for h in range(3))for ZZ in T]
   H={};r=0
   for ZZ in T0:
      O=[ZZ[a]if (a+1)%3==b else ZZ[b].T for a,b in zip(pi,pi[1:]+pi[:1],strict=True)];S=[]
      for j,a in enumerate(pi):
       x=max(P[j][v]for v in range(Q[a])if any(O[j][v,:]))
       y=max(P[j][v]for v in range(Q[a])if any(O[(j-1)%3][:,v]))
       S.append(min(x,y))
      k=tuple(sorted(S));H[k]=H.get(k,0)+1;r+=A[k]
   assert r==V,(i,pi,P,r,V)
   K={}
   for t in T0:
      for (a,x),(b,y),(c,z)in product(*[[(j,v)for j,v in enumerate(M)if v]for M in t]):K[a,b,c]=K.get((a,b,c),0)+x*y*z
   assert {k:v for k,v in K.items()if v}=={(i*Q[1]+j,j*Q[2]+k,k*Q[0]+i):1 for i,j,k in product(*map(range,Q))}
   return dict(leaf_histogram=[(k,v,A[k])for k,v in sorted(H.items())],outer_all_coefficients=int(np.prod(Q))**2)
 def extract0(q):
   if 'source'in q:
      i,pi,K,R=q['source'];h=q['high'];l=q['low'];flag=q['flags'];r=q['large_counts']
   else:
      i=q['source_id'];pi=q['permutation'];K=q['outer_shape'];R=X[i]['source']['rank'];h=q['large_widths'];l=q['small_widths'];flag=q['flags'];r=q['large_counts']
   P=[];G=[];S=[]
   for j,a in enumerate(pi):
      w,g=X[i]['flags'][a][r[j]][flag[j]]
      P.append((h[j],)*r[j]+(l[j],)*(K[j]-r[j]))
      G.append([[str(v)for v in V]for V in eye(K[j]).tolist()]if not r[j]else g)
      S.append([l[j] if w>>k&1 else h[j] for k in range(R)])
   return i,tuple(pi),P,G,S
 def extract1(q):
   i=q['source_id'];pi=q['permutation'];R=X[i]['source'];Q=R['shape'];T=read_atom(Q,D[R['file']]);G=[Matrix(g)for g in q['axis_gauges']];P=q['partitions'];U=[None]*3
   for j,b in enumerate(pi):U[b]=G[j]
   S=[[]for j in range(3)]
   for V in T:
      Z=[U[a].inv()*V[a]*U[(a+1)%3]for a in range(3)]
      O=[Z[a]if (a+1)%3==b else Z[b].T for a,b in zip(pi,pi[1:]+pi[:1],strict=True)]
      for j,a in enumerate(pi):
       x=max(P[j][v]for v in range(Q[a])if any(O[j][v,:]))
       y=max(P[j][v]for v in range(Q[a])if any(O[(j-1)%3][:,v]))
       S[j].append(min(x,y))
   return i,tuple(pi),list(P),q['axis_gauges'],S
 goals=[]
 for K in GOALS:
    J=[]
    if K in two and 'source'in two[K]:J.append(extract0(two[K]))
    if K in J0A:J.append(extract0(J0A[K]))
    J.extend(extract1(u)for u in C0.get(K,[]))
    V=[]
    for i,pi,P,G,S in J:
      if i not in M:continue
      R=X[i]['source']['rank'];Q=X[i]['source']['shape']
      def cost():return sum(lookup(*s)for s in zip(*S,strict=True))
      ini=cost();old=ini;steps=[]
      for _ in range(20):
       moved=False
       for j,a in enumerate(pi):
        n=K[j];p=Q[a];Z=data(i,a);k,l=[x for x in range(3)if x!=j]
        C=[lookup(w,S[k][t],S[l][t])for t in range(R)for w in range(1,n+1)]
        cmd=' '.join(map(str,[n,p,R,len(Z),*C,*(v for W in Z for v in W)]))
        res=subprocess.check_output([str(D0/'audit_D43_exact_axis_budget_dp.run')],input=cmd,text=True)
        b,ind,*widths=map(int,res.split());assert sum(widths)==n and all(w>0 for w in widths)
        if b>=old:continue
        S[j]=[widths[q]for q in Z[ind]];P[j]=widths;G[j]=M[i]['complete_flags'][a][ind][1]
        assert cost()==b,(old,b,cost(),i,pi,K)
        steps.append((j,old,b,widths,ind));moved=True;old=b
       if not moved:break
      W=dict(source_id=i,permutation=pi,prices='E50 plus ordinary closure',partitions=P,gauges=G,initial=ini,final=old,steps=steps);W.update(deep(i,pi,P,G,old))
      print(K,i,ini,old,steps,flush=True)
      V.append(W)
    if V:
       q=min(V,key=lambda a:a['final']);Q=dict(shape=K,details=V,best=q,unrestricted_two_level_direct=two.get(K,{}).get('all_two_level_best',None));goals.append(Q)
       Path('audit_D43_exact_axis_budget_search_result.json').write_text(json.dumps(goals,indent=2)+'\n')
 print('seconds',time.perf_counter()-t,flush=True)
if __name__=='__main__':run([tuple(map(int,z.split('x')))for z in sys.argv[1:]])
