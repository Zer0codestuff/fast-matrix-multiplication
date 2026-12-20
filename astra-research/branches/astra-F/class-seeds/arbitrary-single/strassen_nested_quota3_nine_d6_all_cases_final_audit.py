#!/usr/bin/env python3
"""Independent coverage audit for q3,k9 full-rank exact lower-bound window."""
from pathlib import Path
from collections import Counter,defaultdict
import json,re
P=Path('.')
J=json.load(open('strassen_nested_quota3_nine_d6_filtered_geometry_m0.json'))['orbits'];H={tuple(f):(i,w) for i,f,w,d,s in J};W={i:w for i,w in H.values()};assert len(W)==len(J)==len(H)
M={i:j for i,j,w in (map(int,l.split()) for l in open('strassen_nested_quota3_nine_d6_center_swap_m0.txt'))};assert set(M)==set(W) and all(M[M[i]]==i and W[i]==W[M[i]] for i in W)
D={}
for i,w,c,m,u in (map(int,l.split()) for l in open('strassen_nested_quota3_nine_d6_incidence_embeddings_rank4_line_m0.txt')):
 if u:assert 48<=c<=53 and w==W[i] and (i,c) not in D;D[i,c]=w
assert len(D)==37373 and sum(D.values())==7663734
C=set();B=set();E=defaultdict(set)
def collect(p,name,d):
 for l in p.open():
  if not l.startswith('result '):continue
  q=l.split();f=tuple(map(int,q[1:8]));i,w=H[f];assert int(q[8])==w
  if re.search(r'\bcap 0 complete 1 '+name+r' 0\b',l):d.add(i)
for path in ('center','combined','refined'):
 root=P/f'strassen_nested_quota3_nine_d6_{path}_wave'
 for p in root.glob('batch*'):
  if p.name.endswith('.center.txt') or (path=='center' and p.name.endswith('.result.txt')):collect(p,'center',C)
  if p.name.endswith(('.line.txt','.linepilot.txt')):collect(p,'line',B)

def complete_templates(p):
 T=set()
 for l in p.open():
  if re.search(r'^result .*\bcap 0 complete 1 center 1\b',l):
   q=l.split();f=tuple(map(int,q[1:8]));i,w=H[f];assert int(q[8])==w;T.add(i)
 return T

C0='strassen_nested_quota3_nine_d6_center_'
for p in (*P.glob(C0+'*_chain_m0.json'),P/(C0+'chain_exact_m0.json')):
 stem=p.name.replace('_chain_m0.json','') if p.name.endswith('_chain_m0.json') else C0[:-1]
 source=P/(stem+'_template_m0.txt')
 if not source.exists():continue
 T=complete_templates(source)
 for r in json.load(open(p)):
  i,c=r['geom'],r['code'];assert c in (50,51) and type(r['sat']) is bool
  if (i,c) not in D:continue
  if i in T and not r['sat']:E[i,c].add('chain')

for p in (*P.glob(C0+'*_square_parser_audit_m0.txt'),*P.glob(C0+'auto_*_square_m0.txt')):
 stem=p.name.replace('_square_parser_audit_m0.txt','').replace('_square_m0.txt','')
 s0=P/(stem+'_square_m0.in')
 if not s0.exists():continue
 T={H[tuple(map(int,l.split()[1:8]))][0] for l in s0.open() if l.startswith('profile ')}
 for l in p.open():
  if not l.startswith('profile '):continue
  q=l.split();f=tuple(map(int,q[1:8]));i,w=H[f];assert int(q[8])==w and i in T
  if (i,53) not in D:continue
  if int(q[12])==0 and int(q[-1])==0:E[i,53].add('square')

for p in P.glob('strassen_nested_quota3_nine_d6_four_double_*_four_double_m0.json'):
 for r in json.load(open(p)):
  i,c=r['geom'],r['code'];assert c in (48,52) and r['weight']==W[i]
  if (i,c) not in D:continue
  if r['witness'] is None:E[i,c].add('four-double')

N=defaultdict(Counter);Nw=defaultdict(Counter)
for (i,c),w in sorted(D.items()):
 j=M[i];k='open'
 if c in (48,49) and (i in B or j in B):k='line'
 elif c!=49 and (i in C or j in C):k='center'
 elif (j,c) not in D:k='mate low-words'
 else:
  c0=E[i,c]|E[j,c]
  if c0:k='/'.join(sorted(c0))
 N[c][k]+=1;Nw[c][k]+=w
for c in sorted(N):
 print(c,'cells',sum(N[c].values()),'weighted',sum(Nw[c].values()),'coverage',dict(sorted(N[c].items())),'weighted',dict(sorted(Nw[c].items())))
assert not any(C['open'] for C in N.values())
print('all 37373 orbit-code cells / 7663734 physical weighted obligations covered')
