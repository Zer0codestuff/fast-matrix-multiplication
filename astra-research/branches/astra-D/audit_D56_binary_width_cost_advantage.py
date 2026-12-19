"""Find fixed-chart classical-leaf numerical advantage of real characteristic-two-only profiles."""
from pathlib import Path
from itertools import product, permutations,combinations_with_replacement
from sympy import Matrix
from functools import lru_cache as memo
from fractions import Fraction
import numpy as np
import json,sys,subprocess
from audit_D38_multilevel_outer_flags import read_atom,E,D0

def run():
 J=json.loads(Path('audit_D54_4d_binary_full_flag_boundary_result.json').read_text())
 X=J['source'];Q=X['shape'];r=X['rank'];d=Q[0]
 D={z.get('file'):z for z in json.load(open(D0.parents[2]/'.local/ref/renew/solven.json'))['schemes']if z.get('file')}
 T=read_atom(Q,D[X['file']]);assert all(v.q==1 for U in T for V in U for v in V)
 H=next(z for z in json.loads(Path('audit_D38_multilevel_outer_flags_source12_result.json').read_text())if z['source_id']==12)
 def idx(A):return np.array([[sum((m>>t)&1 for m in M)for t in range(r)]for M in A],dtype=np.int16)
 U=idx([M for M,H0 in H['complete_flags'][0]])
 V=idx([x['masks']for x in J['GF2_only_profiles']])
 print('profiles',len(U),len(V),flush=True)
 AB=[];AB2=[]
 for i in (1,2):
   P=tuple((tuple(k for k in range(Q[i])if any(M[i][k,:])),tuple(k for k in range(Q[i])if any(M[(i-1)%3][:,k])))for M in T)
   S=tuple((tuple(k for k in range(Q[i])if any(int(v)%2 for v in M[i][k,:])),tuple(k for k in range(Q[i])if any(int(v)%2 for v in M[(i-1)%3][:,k])))for M in T)
   assert all(a and b for a,b in S)
   assert P==S # isolate chosen first-axis gauge change, not untouched raw parity losses
   AB.append(P);AB2.append(S)
 shapes=[(v,u)for v in product(range(2,7),repeat=3)for u in product(range(2,7),repeat=3) if max(v)-min(v)<=3 and max(u)-min(u)<=3]
 M=[]
 def evalw(q,k):
   return np.array([min(max(q[i]for i in a),max(q[i]for i in b))for a,b in AB[k]],dtype=np.int16)
 for Y,Z in shapes:M.append(evalw(Y,0)*evalw(Z,1))
 M0=np.stack(M,axis=1).astype(np.float64) # every product/sum is an exact integer far below 2^53
 W=[]
 allocations=[w for w in combinations_with_replacement(range(1,11),4)if len(set(w))>=3 and max(w)-min(w)<=4]
 for w in allocations:
   w=tuple(reversed(w));wi=np.array(w,dtype=np.float64)
   A=wi[U]@M0;B=wi[V]@M0
   X0=A.min(axis=0);X1=B.min(axis=0);dif=X0-X1
   j=int(dif.argmax())
   if dif[j]>0:
      q=int(B[:,j].argmin())
      W.append((int(dif[j]),w,j,q,int(X0[j]),int(X1[j])))
 W.sort(reverse=True);print('fixed width cases with demonstrated gap',len(W),'top',W[:6],flush=True)
 def full(wgt,n,A):
   data=' '.join(map(str,[n,d,r,len(A),*(q*k for k in wgt for q in range(1,n+1)),*map(int,A.ravel())]))
   x,k,*w=map(int,subprocess.check_output([str(D0/'audit_D43_exact_axis_budget_dp.run')],input=data,text=True).split())
   return x,k,w
 O=[];seen=set()
 for raw,w,j,q,*_ in W:
    Y,Z=shapes[j];n=sum(w);ky=(Y,Z,n)
    if ky in seen:continue
    seen.add(ky)
    if len(seen)>150:break
    b,k,w1=full(M[j],n,U);a,l,w2=full(M[j],n,V)
    if a>=b:continue
    E0=J['GF2_only_profiles'][l];G=Matrix(E0['row_gauge']);assert G.det()%2
    P=[G.inv_mod(2),Matrix.eye(3),Matrix.eye(3)];I=[G,Matrix.eye(3),Matrix.eye(3)]
    H0={};M2=0
    for A0 in T:
       X0=[(I[j]*A0[j]*P[(j+1)%3]).applyfunc(lambda q:int(q)%2)for j in range(3)]
       for (i,u),(j,v),(k,z)in product(*[[(h,c)for h,c in enumerate(V)if c]for V in X0]):
          H0[i,j,k]=H0.get((i,j,k),0)^(u*v*z)
       P0=[w2,Y,Z];S=[]
       for j in range(3):
          p=max(P0[j][i]for i in range(Q[j])if any(X0[j][i,:]))
          q=max(P0[j][i]for i in range(Q[j])if any(X0[(j-1)%3][:,i]))
          S.append(min(p,q))
       M2+=S[0]*S[1]*S[2]
    assert M2==a and {q:w for q,w in H0.items()if w}=={(i*Q[1]+j,j*Q[2]+k,k*Q[0]+i):1 for i,j,k in product(*map(range,Q))}
    O.append(dict(shape=(n,sum(Y),sum(Z)),rational_best_classical_leaf=b,binary_witness_classical_leaf=a,savings=b-a,binary_widths=(w2,Y,Z),rational_widths=(w1,Y,Z),row_gauge_mod2=E0['row_gauge'],masks=E0['masks']))
 O.sort(key=lambda t:-t['savings'])
 print('strict any-width',len(O),O[:8],flush=True)
 Path('audit_D56_binary_width_cost_advantage_result.json').write_text(json.dumps(dict(contexts=len(shapes),fixed_widths=len(allocations),raw_matches=len(W),any_width_winners=O),indent=2)+'\n')
if __name__=='__main__':run()
