#!/usr/bin/env python3
"""Bounded local join follower; only completed templates are accepted."""
from pathlib import Path
import subprocess,sys,time,json
D=Path('.')
for j in range(12):
 tag=f'follow{sys.argv[1] if len(sys.argv)>1 else "F155"}_{j:02d}'
 h=subprocess.run(['python3','-B','strassen_nested_quota3_nine_d6_global_progress.py'],capture_output=True,encoding='utf-8')
 if h.returncode:print(h.stderr,flush=True);time.sleep(20);continue
 if not any(c==52 for i,c,w in json.load(open('strassen_nested_quota3_nine_d6_global_progress.json'))['remaining']):break
 stem='strassen_nested_quota3_nine_d6_code52_reuse_'+tag+'_m0'
 with open(stem+'.in','w') as f,open(stem+'.log','w') as l:
  h=subprocess.run(['python3','-B','strassen_nested_quota3_nine_d6_code52_reuse_templates.py',tag],stdout=f,stderr=l)
 if h.returncode:print(tag,'source error:',Path(stem+'.log').read_text()[-500:],flush=True);break
 S=json.load(open(stem+'.cover.json'))
 if not S:print(tag,'no new complete templates',flush=True);time.sleep(45);continue
 with open(stem+'.in') as a,open(stem+'.txt','w') as b,open(stem+'_join.log','w') as e:
  h=subprocess.run(['nice','-n','8','./strassen_nested_quota3_nine_d6_code52_same_singleton.run'],stdin=a,stdout=b,stderr=e)
 if h.returncode:print(tag,'join error',flush=True);break
 R=[]
 for i,w,n,k,p,s in (map(int,l.split()) for l in open(stem+'.txt')):
  assert (w,n)==tuple(S[str(i)][:2]);
  if s:print(tag,'positive necessary template',i,w,n,p,flush=True)
  else:R.append(dict(geom=i,weight=w,code=52,center_templates=n,distinct_centers=k,pair_tests=p,witness=None))
 if R:
  (D/f'strassen_nested_quota3_nine_d6_four_double_{tag}_four_double_m0.json').write_text(json.dumps(R,separators=(',',':'))+'\n')
 print(tag,'checked',len(S),'negative',len(R),'physical weighted representatives',sum(x['weight'] for x in R),flush=True)
 if len(S)!=len(R):break
 time.sleep(40)
