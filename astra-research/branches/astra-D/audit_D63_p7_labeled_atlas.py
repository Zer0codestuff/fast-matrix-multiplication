"""Exact labeled per-pair release Pareto, not only pooled counts, on balanced missing axis p7."""
from fractions import Fraction as F
from math import gcd,lcm,factorial
from collections import Counter
from pathlib import Path
import json,sys,subprocess,time
from audit_D57_common_group_missing_axis import Q,A,D,groups,S
from audit_D57_common_group_threshold_flags import annih

def primitive(row):
 c=lcm(*(x.denominator for x in row));R=[int(x*c)for x in row];g=gcd(*R);assert g
 return [z//g for z in R]

def run(r):
 t=time.time();J=json.loads((D/f'audit_D61_r{r}_span_checkpoint.json').read_text());K={}
 for k in ('left','right'):
  K[k]=[(int(m),tuple(tuple(F(z)for z in row)for row in X))for m,R in J[k]for X in R]
 h=7-r;cap=0
 def source():
  nonlocal cap
  U=[f"{r} {len(K['left'])} {len(K['right'])}"]
  for k in ('left','right'):
   for m,R in K[k]:
    z=[v for row in R for v in primitive(row)];cap=max(cap,*(list(map(abs,z))or[0]));U.append(' '.join(map(str,(m,len(R),*z))))
  return '\n'.join(U)+'\n'
 q=source();b=factorial(h)*(7*cap*cap)**h;assert b<1<<126
 v=subprocess.check_output([str(D/'audit_D63_p7_labeled_feasible.run')],input=q,text=True).splitlines();M={};count=0
 for line in v[1:]:
  m,a,b0=map(int,line.split());count+=1
  c0=c1=0
  for i,(u,v0) in enumerate(groups):
   x=bool(m&(1<<u));y=bool(m&(1<<v0));c0|=int(x or y)<<i;c1|=int(x and y)<<(i+len(groups))
  k=c0|c1;M.setdefault(k,(m,a,b0))
 print(r,'feasible union masks',count,'distinct labeled release signatures',len(M),'pair tests',int(v[0]),flush=True)
 R=[];I={}
 for k,(m,a,b0) in sorted(M.items(),key=lambda z:(-z[0].bit_count(),-z[0])):
  d=(1<<len(R))-1;g=k
  while g and d:
   j=g&-g;g-=j;d&=I.get(j,0)
  if d:continue
  q0=1<<len(R);g=k
  while g:
   j=g&-g;g-=j;I[j]=I.get(j,0)|q0
  W=[2-((k>>i&1)+(k>>(i+len(groups))&1))for i in range(len(groups))]
  R.append(dict(profile=W,raw_mask=m,left_index=a,right_index=b0))
 O=dict(threshold=r,source=S['file'],scope='complete arbitrary GL7(Q) on fixed missing p7 cutoff, labeled vector of all 23 pair-width bins',left_spans=len(K['left']),right_spans=len(K['right']),max_primitive_row_entry=cap,bound_required_integer_minor=b,all_union_masks=count,distinct_labeled_signatures=len(M),minimal_labeled_profiles=len(R),profiles=R,elapsed=time.time()-t)
 (D/f'audit_D63_p7_labeled_atlas-r{r}_result.json').write_text(json.dumps(O,indent=2)+'\n');print({k:v if k!='profiles'else v[:2]for k,v in O.items()},flush=True)
if __name__=='__main__':
 for r in map(int,sys.argv[1:]):run(r)
