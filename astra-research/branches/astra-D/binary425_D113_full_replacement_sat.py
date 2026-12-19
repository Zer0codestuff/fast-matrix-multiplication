from pathlib import Path
from binary425_D109_single_axis_tangent import *
a,b,c=map(Path,__import__('sys').argv[1:4]);seed=int(__import__('sys').argv[4]);T=list(map(tuple,json.loads(a.read_bytes())['pool'][seed]['terms']));R=[]
for l in b.read_text().splitlines():
 if not l.startswith('candidate '):continue
 _,q,i,j,x,y,z,*_=l.split();q,i,j,x,y,z=map(int,(q,i,j,x,y,z))
 for kill,lock in ((i,j),(j,i)):
  f=str(c.with_suffix(''))+f'.s{q}.work'
  k=sat_for(T,kill,f,6,lock,(x,y,z),free_lock_axis=2)
  k['candidate']={'pair':[i,j],'changed':lock,'instance':[x,y,z]};R.append(k)
  print({k:v for k,v in k.items() if k!='terms'},flush=True)
  c.write_text(json.dumps({'shape':[4,2,5],'input_log':str(b),'checks':R},indent=2)+'\n')
  if 'terms' in k:raise SystemExit(0)
if not R:c.write_text(json.dumps({'shape':[4,2,5],'input_log':str(b),'checks':R},indent=2)+'\n')
