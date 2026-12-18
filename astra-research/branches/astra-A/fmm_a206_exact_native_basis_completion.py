"""Complete the expanded native rank with one exact square pivot-minor solve."""
from fmm_a174_expanded_pool_bridge import *
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching,connected_components
from flint import fmpz_mat
import time

def main():
 import argparse
 p=argparse.ArgumentParser();p.add_argument('A176',type=Path);p.add_argument('A205',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
 Z=json.loads(a.A176.read_bytes());X=json.loads(a.A205.read_bytes());sh=tuple(Z['shape']);N=[tuple(tuple(t) for t in s) for s in Z['native_base']];E=[tuple(tuple(t) for t in s) for s in Z['extra_columns']];L=N+E;R=Z['result'][0];last=Z['result'][-1];n0=R['directions'];n1=last['directions'];p0=Z['prime'];start=time.monotonic()
 assert n0==1973 and n1==len(L)==2632
 H={};qdot=0
 # Certify old base + every non-pivot new coordinate spans the whole catalog using exact relation inputs.
 for r in X['independent_projected_relations']:
     v={i:u*pow(d,-1,p0)%p0 for i,u,d in r['relation'] if i>=n0 and u%p0}
     while v:
         k=min(v);f=v[k];W=H.get(k)
         if W is None:
             s=pow(f,-1,p0);H[k]={i:u*s%p0 for i,u in v.items()};break
         for i,u in W.items():
             z=(v.get(i,0)-f*u)%p0
             if z:v[i]=z
             elif i in v:del v[i]
     else:raise ValueError('input relation dependency')
 C=[i for i in range(n0,n1) if i not in H];assert len(C)==99
 P=[i if t==0 else len(N)+i for t,i in Z['pivot_labels'][:R['native_mod_rank']]]
 assert len(P)==1143 and max(P)<n0
 G,I=compact([L[i] for i in P+C],sh,p0);assert len(I)==1159 and I[:len(P)]==list(range(len(P)))
 Q=P+C;J=[Q[i] for i in I];J0=[j for j in Q if j not in set(J)];assert len(J0)==83
 # Square pivot rows and sparse source contractions.
 anchor=sorted(G);n=len(anchor);T={k:i for i,k in enumerate(anchor)}
 A0=[dict(sp((L[i],1),sh)) for i in J];A1=[dict(sp((L[i],1),sh)) for i in J0]
 M=[[u.get(k,0) for u in A0] for k in anchor];B=[[u.get(k,0) for u in A1] for k in anchor]
 D=csr_matrix(M);match=maximum_bipartite_matching(D,perm_type='column');assert sorted(map(int,match))==list(range(n));K={}
 for i in range(n):
     for m in range(D.indptr[i],D.indptr[i+1]):
         j=int(D.indices[m]);k=int(match[i]);K[j,k]=1
 Q0=csr_matrix(([1]*len(K),list(zip(*K))),shape=(n,n));s,W=connected_components(Q0,directed=True,connection='strong');dist=Counter(map(int,W));
 print(dict(stage='square pivot',rank=len(J),extra_checks=len(J0),sparse_rows=len(anchor),structural_scc=Counter(dist.values()),elapsed=time.monotonic()-start),flush=True)
 A=fmpz_mat(M);D=fmpz_mat(B);E=A.solve(D);assert A*E==D
 print(dict(stage='exact pivot solve',elapsed=time.monotonic()-start),flush=True)
 relations=[]
 for k,U in enumerate(A1):
    z=[E[i,k] for i in range(n)];den=math.lcm(*(int(w.denominator) for w in z));C0=[(i,int(w.numerator)*(den//int(w.denominator))) for i,w in enumerate(z) if w]
    R0={h:-den*m for h,m in U.items()}
    for i,c in C0:
       for h,v in A0[i].items():R0[h]=R0.get(h,0)+c*v
    if any(R0.values()):print('FAIL',k,sum(bool(v) for v in R0.values()),flush=True);raise ValueError('uncancelled exact full triple coordinates')
    relations.append(dict(target=J0[k],denominator=str(den),coefficients=[(J[i],str(c)) for i,c in C0]));
 print(dict(stage='verified all exact triple columns',total=len(relations),elapsed=time.monotonic()-start),flush=True)
 with a.out.open('x') as q:json.dump(dict(native_columns=n1,exact_native_rank=len(J),native_mod_rank=len(J),prime=p0,priority_inputs=[str(a.A176),str(a.A205)],
   independent_relation_rank_on_659_new_cols=len(H),native_basis_indices=J,pivot_Brent_rows=anchor,
   exact_full_triple_dependencies=relations,total_full_dependencies=len(relations),combined_D13_modular_rank=len(J)+last['D13_mod_quotient_rank'],D13_exact_quotient_rank=311,
   scope='All 2,632 native primitive directions, with exact K=1159 spanning certificate. All 83 remaining directions verified exactly at every raw Brent coefficient after the 560 proved relation eliminations. D13 rank uses the two preverified independent relations and modular minor.'),q,indent=2);q.write('\n')
if __name__=='__main__':
 import math
 main()
