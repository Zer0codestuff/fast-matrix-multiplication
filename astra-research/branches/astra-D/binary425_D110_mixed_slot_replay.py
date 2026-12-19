from pathlib import Path
from binary425_D109_single_axis_tangent import *
a,b,c=map(Path,__import__('sys').argv[1:]);J=json.loads(b.read_bytes());T=list(map(tuple,json.loads(a.read_bytes())['pool'][J['seed']]['terms']));R=[]
for q,row in enumerate(J['results']):
 for j,t in enumerate(row['candidates']):
  z=sat_for(T,t['kill'],str(c.with_suffix(''))+f'.s{q}.{j}',8,t['change'],t['replacement'])
  z['candidate']=t;R.append(z);print({k:v for k,v in z.items() if k!='terms'},flush=True)
  c.write_text(json.dumps({'shape':[4,2,5],'input':str(b),'checks':R},indent=2)+'\n')
  if 'terms' in z:raise SystemExit(0)
