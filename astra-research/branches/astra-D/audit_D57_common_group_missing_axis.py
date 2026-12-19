"""Exact unrestricted positive widths, missing outer axis, all coordinate release profiles."""
from pathlib import Path
from itertools import permutations,product
from collections import defaultdict,Counter
from fractions import Fraction
import sys,json,time,subprocess
from audit_E_F03_common_factor import E,D,extract
J=json.loads((E/'F03-OUTER-COMMON-GROUPING-cap96-mode0.json').read_text());S=J['sources'][156];Q=tuple(S['shape']);A,sha=extract(S['file'],Q)
groups=[tuple(g)for j,g in S['groups']if j==0];assert sorted(k for g in groups for k in g)==list(range(46))
G=[(a,b,c)for a in range(1,97)for b in range(a,97)for c in range(b,97)]
R=dict(zip(G,map(int,(D/'audit_E_F03_strong_ungrouped_cap96.txt').read_text().split()),strict=True))
Z=(E/'F05-BROAD-UNGROUPED-TABLE-cap96.txt')
if Z.exists():
 for q,r in zip(G,map(int,Z.read_text().split()),strict=True):R[q]=min(R[q],r)

def get_profile(U):
 lut={a:b for b,a in enumerate(U)}
 return [max(min(lut[b]for a,b in X[1]),min(lut[a]for a,b in X[2]))for X in A]
H={}
for u in permutations(range(Q[2])):
 t=get_profile(u);z=tuple(sorted(Counter(tuple(sorted((t[i],t[j])))for i,j in groups).items()));H.setdefault(z,u)
H=list(H.items());print('exact outer axis',Q[2],'coordinate permutations 5040, distinct pair release histograms',len(H),flush=True)
@staticmethod
def pricing(a,b,n):
 K=[0]+[R[tuple(sorted((a,b,c)))]for c in range(1,97)]
 for c in range(97,2*n+1):K.append(min(K[k]+K[c-k]for k in range(1,c//2+1)))
 return K[:2*n+1]

def run(cases):
 X=[];M=[]
 for a,b,n in cases:
  a0=2*a;b0=4*b;K=pricing(a,b,n);P=[f'{Q[2]} {n} {len(H)}',' '.join(map(str,K))]
  for i,(V,u)in enumerate(H):P.append(' '.join(map(str,(i,len(V),*(v for (k,l),m in V for v in (k,l,m))))))
  X.extend(P);base=tuple([n//Q[2]+int(i<n%Q[2])for i in range(Q[2])]);baseline=min(sum(m*K[base[i]+base[j]]for (i,j),m in V)for V,u in H)
  M.append((a,b,n,K,baseline,base,R[tuple(sorted((a0,b0,n)))]))
 T=time.time();res=subprocess.check_output([str(D/'audit_D57_common_group_missing_axis.run')],input='\n'.join(X)+'\n',text=True)
 P=[]
 for (a,b,N0,K,c,base,ung),line in zip(M,res.splitlines(),strict=True):
  n,best,r,num,*w=map(int,line.split());assert n==N0 and sum(w)==n
  H0,u=H[best];assert r==sum(m*K[w[i]+w[j]]for (i,j),m in H0)
  h=tuple(sorted((a*2,b*4,n)));P.append(dict(dims=[a*2,b*4,n],shape=h,prior_ungrouped=ung,balanced_grouped=c,best=r,benefit_balanced=c-r,widths=w,balanced_widths=base,count_of_width_partitions=num,perm=u,sorted_leaf_histogram=[[a,b,w[i]+w[j],m,K[w[i]+w[j]]]for (i,j),m in H0]));print(P[-1],flush=True)
 Z0=dict(outer_file=S['file'],outer_shape=Q,outer_rank=46,outer_formula_sha256=sha,exact_pair_profiles=len(H),support='all 5,040 missing-axis coordinate permutations; all positive non-increasing widths with fixed total, two other axes remain literal uniform; sorted verified Q catalogue with ordinary subadditivity continuation above96',results=P,seconds=time.time()-T)
 (D/('audit_D57_common_group_missing_axis_result.json' if (16,16,57) in cases else 'audit_D57_common_group_missing_axis_extra_result.json')).write_text(json.dumps(Z0,indent=2)+'\n');print(Z0['seconds'],flush=True)
if __name__=='__main__':run([tuple(map(int,s.split(',')))for s in sys.argv[1:]])
