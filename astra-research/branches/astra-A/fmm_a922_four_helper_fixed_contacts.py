"""Re-use the exact shift obstruction on the four remaining rational packets."""
import argparse,time
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--packet',type=int,default=-1);opt=p.parse_args()
deadline=time.monotonic()+opt.seconds
S=Path('fmm_a854_rational_shift_contact_one_exception.py').read_text().split("data=json.load")[0]
S=S.replace("I=json.load", "if 'uvw' not in O:O['uvw']=[O[k]for k in 'uvw']\nI=json.load",1)
needle="   for scales in itertools.product([1,-1,2,-2,Q(1,2),Q(-1,2)],repeat=len(J)-1):"
assert S.count(needle)==1
S=S.replace(needle,needle+"\n    if time.monotonic()>=deadline:return list(out.values())")
exec(S,globals())
F=json.load(open('FMM-A859-rational-helper-horn-sectors.json'))['result']['open']
out=[]
for ix,record in enumerate(F):
 if opt.packet>=0 and ix!=opt.packet:continue
 if time.monotonic()>=deadline:break
 W=cons(record['helpers']);n=sum(x['proof']is not None and x['proof']['exception']is None for x in W)
 dt=dict(packet=ix,helpers=record['helpers'],candidates=W,closed=bool(n),complete=time.monotonic()<deadline)
 out.append(dt)
 print(ix,record['helpers'],'fixed contacts',len(W),'certificates',n,'complete',dt['complete'],flush=True)
 f=Path(f'FMM-A922-four-helper-fixed-contacts-packet{ix}.json')
 with f.open('x')as file:json.dump(dt,file,indent=2,default=str);file.write('\n')
print('TOTAL',len(out),sum(x['closed']for x in out),flush=True)
