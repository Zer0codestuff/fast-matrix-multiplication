"""Use D45's constructive common splitting basis to reduce the overhead at the exact same support path."""
from pathlib import Path
from itertools import product,combinations,permutations
from fractions import Fraction
from math import prod
from sympy import Matrix,eye,zeros
from functools import lru_cache as memo
from collections import defaultdict
import json,time,sys
from audit_D38_multilevel_outer_flags import nth_intersections,read_atom,E,D0,canonical
from audit_D38_multilevel_mixedcell_counterexample import ray
from audit_D42_smith_flag_lattices import locunit,locscalar

@memo(None)
def rank(W):return Matrix(W).rank() if W else 0
def row(M):
 return tuple(tuple(v)for v in M.tolist())
def annihilator(V,q):
 return tuple(tuple(v)for v in (Matrix(V)if V else zeros(0,q)).nullspace())
def intersect(X,Y,q):
 return canonical(annihilator(annihilator(X,q)+annihilator(Y,q),q),q)
def candidates(X,S):
 q=X[0].rows
 U0=tuple(tuple(v)for v in eye(q).tolist())
 # Increasing X and increasing reverse-S flags; add explicit endpoints and dedup.
 A=list(dict.fromkeys([(),*[canonical(row(W.T),q)for W in X],U0]))
 B=list(dict.fromkeys([(),*[canonical(annihilator(row(V.T),q),q)for V in S[::-1]],U0]))
 L=[[intersect(a,b,q)for b in B]for a in A]
 cell=[]
 for i in range(1,len(A)):
  for j in range(1,len(B)):
   H=L[i][j];Lo=canonical(L[i-1][j]+L[i][j-1],q);l=len(H)-len(Lo)
   if not l:continue
   C=[]
   for Z in combinations(H,l):
     if rank(Lo+Z)==len(H):C.append(tuple(ray(z)for z in Z))
   assert C;cell.append(C)
 assert sum(len(k[0])for k in cell)==q
 for V in product(*cell):
   W=sum(V,())
   assert rank(W)==q
   # Only enumerate row placements consistent with all prefix and tail flags.
   valid=[]
   for w in W:
     r0=next((i for i,M in enumerate(X)if M.row_join(Matrix(w)).rank()==M.cols),q-1)
     r1=max((i+1 for i,M in enumerate(S)if not any(Matrix([w])*M)),default=0)
     valid.append(max(r0,r1))
   for order in permutations(range(q)):
     if all(valid[a]<=b for b,a in enumerate(order)):
       R=Matrix([W[i]for i in order]);e=R.det()
       if locunit(e.p,(2,)):yield R

def run(goal):
 J=json.loads(Path('audit_D41_retarget_unbalanced_expanded_astra_d5_s12-14-19-20_result.json').read_text())
 R=next(q for q in J['winners']if tuple(q['shape'])==goal)
 CC=json.loads(Path('audit_D44_dyadic_6d_physical_spectrum_result.json').read_text())
 C=next(q for q in CC if tuple(q['shape'])==goal)
 i=R['source_id'];j0=R['varied_axis'];assert R['permutation']==[0,1,2] and j0==2
 Q=tuple(C['source']['shape']);D={z.get('file'):z for z in json.load(open(D0.parents[2]/'.local/ref/renew/solven.json'))['schemes']if z.get('file')}
 T=read_atom(Q,D[C['source']['file']]);U=[Matrix(g)for g in R['axis_gauges']];P=R['partitions']
 mask=C['spectrum']['masks'];S=C['spectrum']['minimal_localizations'][0]['chain']
 L,Li,_=nth_intersections([z[j0].T for z in T],Q[j0]);R1,Ri,_=nth_intersections([z[j0-1]for z in T],Q[j0])
 def shape(Z):
    K=[]
    for j in range(3):
       q=max(P[j][a]for a in range(Q[j])if any(Z[j][a,:]))
       r=max(P[j][b]for b in range(Q[j])if any(Z[(j-1)%3][:,b]))
       K.append(min(q,r))
    return K
 # Arithmetic metrics count block-linear outer maps only, no leaf DAG assumptions.
 def score(G):
    V=U[:j0]+[G];I=[g.inv()for g in V];A=[];K=[];w0=w1=nn=sc=0;h=0
    for Z0 in T:
      Z=[I[j]*Z0[j]*V[(j+1)%3]for j in range(3)];A.append(Z);B=shape(Z);K.append(tuple(sorted(B)))
      for j in range(3):
       k=(j+1)%3;occ=[0]*B[j];u=0
       for a,b in product(range(Q[j]),range(Q[k])):
        c=Z[j][a,b]
        if not c:continue
        x=min(P[j][a],B[j]);y=min(P[k][b],B[k]);assert x>0 and y>0
        u+=x*y;nn+=1
        h=max(h,abs(int(c.p)).bit_length(),int(c.q).bit_length())
        if abs(c)!=1:sc+=x*y
        for z in range(x):occ[z]=max(occ[z],y)
       w0+=u-sum(occ);w1+=u
    H=list(sorted((q,K.count(q))for q in set(K)))
    return (w0,sc,w1,nn,h),H,A
 s0,H,_=score(U[j0]);it=0;S0=set();winner=None
 for V in candidates([Li[a]for a,b in S],[Ri[b]for a,b in S]):
    k=tuple(V); 
    if k in S0:continue
    S0.add(k);it+=1;G=V.inv();assert all(locscalar(v,(2,))for v in G)
    M=[]
    for r in range(1,Q[j0]):
       a,b=V[:r,:],G[:,:r]
       M.append(sum(1<<l for l,Z in enumerate(T)if not any(a*Z[j0])or not any(Z[j0-1]*b)))
    assert M==mask,(M,mask)
    s,h,Z=score(G);assert H==h
    if winner is None or s<winner[0]:winner=(s,G,Z)
 assert winner
 s1,G,T0=winner
 E0=defaultdict(Fraction)
 for W in T0:
   for (i,x),(j,y),(k,z)in product(*[[(p,r)for p,r in enumerate(M) if r]for M in W]):
      E0[i,j,k]+=Fraction(str(x*y*z))
 assert {k:v for k,v in E0.items()if v}=={(i*Q[1]+j,j*Q[2]+k,k*Q[0]+i):1 for i,j,k in product(*map(range,Q))}
 Z=dict(shape=goal,candidates=it,baseline_metrics=s0,optimized_metrics=s1,metric_labels=['outer-block local overlap additions','outer-map nonunit scalar coefficient cells','outer-map weighted entry count','outer-map nonzero coefficient count','max raw numerator/denominator bit'],gauges=[[[str(v)for v in row]for row in W.tolist()]for W in U[:j0]+[G]],partitions=P,profile=M,same_leaf_histogram_as_D43=H,outer_checks=prod(Q)**2,rank_bound_unchanged=True)
 Path('audit_D46_'+'x'.join(map(str,goal))+'_sparse_dyadic_gauge_result.json').write_text(json.dumps(Z,indent=2)+'\n');print(Z,flush=True)
if __name__=='__main__':run(tuple(map(int,sys.argv[1].split(','))))
