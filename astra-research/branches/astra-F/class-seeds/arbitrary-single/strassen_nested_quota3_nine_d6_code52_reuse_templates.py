#!/usr/bin/env python3
import json,sys
from pathlib import Path
D=Path('.')
H={tuple(f):(i,w) for i,f,w,d,s in json.load(open('strassen_nested_quota3_nine_d6_filtered_geometry_m0.json'))['orbits']}
P={i:j for i,j,w in (list(map(int,l.split())) for l in open('strassen_nested_quota3_nine_d6_center_swap_m0.txt'))}
L=json.load(open('strassen_nested_quota3_nine_d6_global_progress.json'));R={i for i,c,w in L['remaining'] if c==52}
root=sys.argv[1] if len(sys.argv)>1 else 'auto'
contains=sys.argv[2] if len(sys.argv)>2 else ''
S=set();sel={};num=0
for p in sorted(D.glob('strassen_nested_quota3_nine_d6_center_*_template_m0.txt'))+sorted(D.glob('strassen_nested_quota3_nine_d6_four_double_*_template_m0.txt'))+list(D.glob('strassen_nested_quota3_nine_d6_code52_only_*_template_m0.txt')):
 if contains and contains not in p.name:continue
 B=[];key=None
 for l in p.open():
  if not l.endswith('\n'):continue
  q=l.split()
  if not q or q[0] not in ('template','result'):raise ValueError((p,l))
  f=tuple(map(int,q[1:8]));i,w=H[f]
  if key!=f:
   assert not B;key=f
  if q[0]=='template':
   if (i in R or P[i] in R) and i not in S and P[i] not in S:B.append(q[8:])
  else:
   if (i in R or P[i] in R) and i not in S and P[i] not in S and 'complete 1 ' in l:
    assert w==int(q[8]) and len(B)>=int(q[-1]),(p.name,i,w,len(B),q)
    print(i,w,len(B));
    for t in B:assert len(t)==15;print(*t)
    S.add(i);sel[i]=(w,len(B),p.name);num+=len(B)
   B=[];key=None
print('complete representatives',len(S),'templates',num,'missing',len(R-(S|{P[i] for i in S})),file=sys.stderr)
(D/f'strassen_nested_quota3_nine_d6_code52_reuse_{root}_m0.cover.json').write_text(json.dumps(sel,separators=(',',':'))+'\n')
