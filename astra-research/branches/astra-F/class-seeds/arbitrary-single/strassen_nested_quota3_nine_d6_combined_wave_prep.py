#!/usr/bin/env python3
"""Complete staged q3,k9 full-rank pair-only center/line queue with exact paired-mode swap."""
import json,re
from collections import Counter
from pathlib import Path
H={i:(tuple(f),w,d,s) for i,f,w,d,s in json.load(open('strassen_nested_quota3_nine_d6_filtered_geometry_m0.json'))['orbits']}
I={f:i for i,(f,w,d,s) in H.items()}
P={}
for l in open('strassen_nested_quota3_nine_d6_rank2_incidence_m0.txt'):
 *f,w,r,c,n,k,v,m=map(int,l.split());P[I[tuple(f)]]=(r,c,n,k)
A={}
for l in open('strassen_nested_quota3_nine_d6_incidence_embeddings_m0.txt'):
 i,w,c,m,y=map(int,l.split())
 if y and 48<=c<=53:A[i]=A.get(i,0)|(1 if c!=49 else 2)
S={i:j for i,j,w in (list(map(int,l.split())) for l in open('strassen_nested_quota3_nine_d6_center_swap_m0.txt'))}
assert set(S)==set(H)==set(P);assert all(S[S[i]]==i and H[i][1]==H[S[i]][1] for i in S)
D=Path('strassen_nested_quota3_nine_d6_combined_wave');D.mkdir(exist_ok=True)
Done=set()
for q in Path('strassen_nested_quota3_nine_d6_center_wave').glob('batch*.result.txt'):
 for l in q.read_text().splitlines():
  if l.startswith('result ') and 'complete 1 center 0' in l:Done.add(I[tuple(map(int,l.split()[1:8]))])
print('negative direct previous',len(Done));assert len(Done)==792
Q={1:[],2:[],3:[]};label=Counter();reg={}
for i,j in S.items():
 if i>j:continue
 # If either orbit was entirely excluded for a relation by the complete low-word test,
 # that mate already excludes any putative decomposition carrying this condition.
 c=A.get(i,0)&A.get(j,0)
 if c&1 and (i in Done or j in Done):c^=1;label['center transport/direct']+=1
 if not c:continue
 m=min((i,j),key=lambda k:(P[k], H[k][0]))
 f,w,d,s=H[m]
 Q[c].append((P[m],m,f,w))
 reg[m]={'paired':j if m==i else i,'weight':w,'conditions':c}
label.update({k:len(v) for k,v in Q.items()});print('reps queued',dict(label))
for c,L in Q.items():
 L.sort()
 for k in range(0,len(L),52):
  (D/f'batch{c}_{k//52:03}.in').write_text(''.join(' '.join(map(str,(*f,w)))+'\n' for p,i,f,w in L[k:k+52]))
(D/'index.json').write_text(json.dumps(reg,separators=(',',':'))+'\n')
