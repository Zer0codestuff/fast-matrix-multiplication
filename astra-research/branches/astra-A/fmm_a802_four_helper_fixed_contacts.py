"""One exact contact test per family on the highest-dimensional free axis."""
import argparse,collections,json,subprocess
from pathlib import Path
src=open('fmm_a793_three_helper_bridge_lift.py').read().split("out=[];t0=")[0]
exec(src)
F=json.load(open('FMM-A799-unpeelable-small-helpers-and-contacts.json'))
H={tuple(tuple(x)for x in k):v for k,v in F['contacts']}
maps=[comp([x[k]for x in base])for k in range(3)]
dim=[len(y[1])for y in maps]
assert dim==[11,9,8]
def loc(k,x):
 return coords(x,maps[k][0])
Q0=[tuple(loc(k,x)for k,x in enumerate(v))for v in base]
rows=[xr(pair(v,w,8)for u,v,w in Q0 if u>>i&1)for i in range(11)]
BN,_=comp(rows)
results=[];closed=set()
for k,C in sorted(H.items(),key=lambda x:-len(x[1])):
 if tuple(x[0]for x in k)!=(1,2):continue
 v,w=[loc(ax,z)for ax,z in k]
 if coords(pair(v,w,8),BN) is not None:
  results.append(dict(contact=k,helpers=C,status='already_in_target'));continue
 if all(tuple(S)in closed for S in C):continue
 inp=[f'9 8 11 {v} {w} {v} 14',*[' '.join(map(str,[y,z,x]))for x,y,z in Q0]]
 W=subprocess.run(['tmp/fmm_a794','0','15'],input='\n'.join(inp)+'\n',text=True,capture_output=True,timeout=18)
 assert W.returncode==0
 if W.stdout.splitlines()[-1]=='FINAL counts 0 1 0':
  closed.update(tuple(S)for S in C);st='excluded'
 else:st='nonclosure'
 print(k,st,C,W.stdout.splitlines()[0],flush=True)
 results.append(dict(contact=k,helpers=C,status=st,input=inp,output=W.stdout))
print('closed helper sets',sorted(closed),'count',len(closed),flush=True)
with open('FMM-A802-four-helper-fixed-contact-closed.json','x')as f:
 json.dump(dict(results=results,closed=sorted(closed)),f,indent=2);f.write('\n')
