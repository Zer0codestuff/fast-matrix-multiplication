#!/usr/bin/env python3
"""Exact finite quotient class-set line deficiency for dimensions 2 through 4."""
from collections import Counter
import json
from pathlib import Path
def rk(S):
 B={}
 for a in S:
  while a:
   i=a.bit_length()-1
   if i not in B:B[i]=a;break
   a^=B[i]
 return len(B)
out={}
for q in range(2,5):
 n=(1<<q)-1
 lines=[(1<<(a-1))|(1<<(b-1))|(1<<((a^b)-1)) for a in range(1,n+1) for b in range(a+1,n+1) if a^b>b]
 H=Counter();K=Counter();W=[]
 for s in range(1<<n):
  A=[i for i in range(1,n+1) if s>>(i-1)&1]
  if rk(A)!=q:continue
  t=rk(l for l in lines if s&l==l);d=len(A)-q-t
  H[len(A),d]+=1;K[d]+=1
  if d>=4:W.append((A,t,d))
 aff={tuple(a for a in range(1,n+1) if (a&f).bit_count()%2) for f in range(1,n+1)}
 if q==4:
  assert {tuple(A) for A,t,d in W}==aff
  assert len(W)==15 and all((len(A),t,d)==(8,0,4) for A,t,d in W)
 else:assert not W
 print(q,'span-full subsets',sum(K.values()),'histogram',dict(K),'passing',len(W))
 out[q]={'full_span_subsets':sum(K.values()),'deficiency_counts':K,'fixed_m_counts':[(k,n) for k,n in sorted(H.items())],'passing':W}
Path('strassen_nested_quota_rect_line_deficiency.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
