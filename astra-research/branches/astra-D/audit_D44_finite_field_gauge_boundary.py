"""Finite primes at which constraint joins fail base change; compare exact whole support frontiers."""
from pathlib import Path
from sympy import Matrix,factorint
from functools import lru_cache as memo
import sys,json,subprocess
from audit_D38_multilevel_outer_flags import nth_intersections,read_atom,E,D0
from audit_D42_smith_flag_lattices import kernel,snf

def exceptional(T,j):
 q=T[0][j].rows;O=set();Q=[]
 for A in [(M[j].T for M in T),(M[(j-1)%3]for M in T)]:
   A=list(A);m,B,p=nth_intersections(A,q);C=[]
   for H in B:
      X=kernel(H.T).T
      assert X.cols==q
      for G in A:
        V=Matrix.vstack(X,G);Y=snf(V,False)
        for u in Y.diagonal():
          if not u:continue
          s={int(v)for v in factorint(abs(int(u)))};O|=s
          if s:C.append((X.tolist(),G.tolist(),int(u),tuple(sorted(s))))
   Q.append(C)
 return sorted(O),Q
def run(S):
 D={z.get('file'):z for z in json.load(open(D0.parents[2]/'.local/ref/renew/solven.json'))['schemes']if z.get('file')}
 M=json.loads(Path('audit_D38_multilevel_outer_flags_full_p3_results.json').read_text());Z=[];xrow=[];E0={}
 for U in M:
  i=U['source_id'];Q=U['source']['shape'];R=U['source']['rank']
  if i not in S:continue
  T=read_atom(Q,D[U['source']['file']])
  if any(v.q!=1 for W in T for V in W for v in V):continue
  for j,q in enumerate(Q):
    if q!=3:continue
    primes,H=exceptional(T,j);print(i,j,'exceptional',primes,flush=True)
    F={tuple(v)for v,_ in U['complete_flags'][j]}
    E0[i,j]=U['source'],F,primes,H
    rows=[]
    for O in T:
      for X in (O[j].T,O[(j-1)%3]):
         R0=[list(x)for x in X.tolist()if any(x)]
         rows.append(' '.join(map(str,[len(R0),*sum(R0,[])])))
    for p in (2,3,5,7,11):
      Z.append(f'{i} {j} {R} {p}\n'+'\n'.join(rows)+'\n')
 A=subprocess.run([str(D0/'audit_D44_finite_field_flag_menu.run')],input=f'{len(Z)}\n'+''.join(Z),text=True,stdout=subprocess.PIPE,check=True)
 F=iter(A.stdout.splitlines());C=[]
 for a in F:
   i,j,p,raw,n=map(int,a.split());R,Q,E1,H=E0[i,j];P={}
   for t in range(n):
    x,y,*W=map(int,next(F).split());P[x,y]=[W[k:k+3]for k in (0,3,6)]
   def dom(a,b):return all(x|y==y for x,y in zip(a,b,strict=True))
   B=[(m,G)for m,G in P.items()if not any(dom(m,q)for q in Q)]
   # If no constraint intersection drops mod p, every modular profile lifts p-locally.
   if p not in E1:assert not B,(i,j,p,B)
   L=[q for q in Q if not any(dom(q,m)for m in P)]
   Z=dict(source=R,source_id=i,axis=j,prime=p,join_rank_exception_primes=E1,Q_maximal=len(Q),Fp_maximal=len(P),Fp_raw=raw,new_Fp_only_profiles=B,lost_Q=L)
   C.append(Z)
   print(i,j,p,raw,len(P),'Fp-only',len(B),'lost Q',len(L),flush=True)
 Path('audit_D44_finite_field_gauge_boundary_result.json').write_text(json.dumps(C,indent=2)+'\n')
if __name__=='__main__':run(set(map(int,sys.argv[1:])))
