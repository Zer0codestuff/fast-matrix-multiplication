from pathlib import Path
import json
from fmm_a478_coupled_macro_substitution_closure import compact
D=json.load(open('FMM-A480-heterogeneous-macro-exterior-size7.json'));T=json.load(open('FMM-A467-local-mm-core-physical-gauge-orbits.json'))['cores'][3]['canonical_slots'];R=[]
for i,q in enumerate(D['classes']):
 c=q['certificate']
 if q['bound']>=28 or not c or c['compressed']!=4 or c['matrix_rank'] not in (79,80):continue
 I=q['rep'];X=[compact([T[j][i]for j in I])for i in range(3)];d=[v[0]for v in X];T0=[(u<<(d[0]*i),v<<(d[1]*i)if i<3 else v|(v<<d[1])|(v<<(2*d[1])),w<<(d[2]*i))for i in range(4)for u,v,w in zip(*(a[1]for a in X))];q0=[d[0]*4,d[1]*3,d[2]*4];k=c['axis'];a,b=[i for i in range(3)if i!=k]
 D1=[(t[a],sum(((t[k]&y).bit_count()%2)<<j for j,y in enumerate(c['projection'])),t[b])for t in T0]
 R.append((i,q0[a],q0[b],c['exterior'],c['matrix_rank'],D1));print(i,q['rep'],q0[a],q0[b])
with open('FMM-A600-near-tight-seven-packet-input-verified.txt','x')as fp:
 print(len(R),file=fp)
 for i,a,b,p,r,S in R:
  print(i,a,b,p,r,len(S),file=fp)
  for t in S:print(*t,file=fp)
