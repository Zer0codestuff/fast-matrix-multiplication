#!/usr/bin/env python3
"""Verify relaxed-frame final selector tests for q2 k6, occupancy (3,2,1)."""
from strassen_nested_seed49 import *
import sys

def inner(m,x):return sum(((x&((m>>(4*i))&15)).bit_count()%2)<<i for i in range(4))

def check(m):
 Q=json.loads((H/'strassen_nested_output_capacity.json').read_text())[m];S=Q['decomposable_outer_selectors'];A=[bitcode(t[(m+1)%3]) for t in F0];B=[bitcode(t[(m+2)%3]) for t in F0]
 assert all(any(not ((x&A[j]).bit_count()%2) for x,y in S[i]) for i in range(7) for j in range(7) if i!=j)
 assert all(any(not ((y&B[j]).bit_count()%2) for x,y in S[i]) for i in range(7) for j in range(7) if i!=j)
 f=H/f'strassen_nested_universal_quota2_check32_m{m}.summary';L=next((x for x in f.read_text().splitlines() if x.startswith('check32 ')),None);assert L
 fields=list(map(int,L.split()[1:5]));hard=int(L.split()[-1]);assert fields[-1]<=40 and hard==0
 ct=Counter();witness=[]
 for l in (H/f'strassen_nested_universal_quota2_check32_m{m}.log').read_text().splitlines():
   if not l.startswith('check32 '):continue
   e,j,k,*r=map(int,l.split()[1:]);M=[tuple(r[u:u+2]) for u in range(0,6,2)]
   alt=[]
   for u,v in combinations(range(3),2):
      fail=next(((x,y) for x,y in S[e] if (inner(M[u][0],x),inner(M[u][1],y))!=(inner(M[v][0],x),inner(M[v][1],y))),None)
      alt.append((u,v,fail))
   assert all(z for _,_,z in alt)
   witness.append({'leaf':e,'outer_sides':[j,k],'trio':M,'alternating_disagreement_selectors':alt});ct['no_equal_pair']+=1
 assert ct['no_equal_pair']==fields[-1]
 t={'mode':m,'outer_check_counts':fields,'alternation_witnesses':witness}
 print(m,fields,'no equal projected pair',ct['no_equal_pair'],flush=True)
 return t
if __name__=='__main__':
 J=[check(m) for m in map(int,sys.argv[1:] or (0,1,2))]
 (H/'strassen_nested_quota2_check32_replay.json').write_text(json.dumps(J,separators=(',',':'))+chr(10))
