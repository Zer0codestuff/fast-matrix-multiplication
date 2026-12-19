"""Conclude exact one-axis slot-deletion search for all distinct oblique relaxed candidates."""
from pathlib import Path
import collections,json,itertools,sys,time
from binary425_D109_single_axis_tangent import *
lo,hi=map(int,sys.argv[1:3])
J=json.loads(Path('binary425-D166-two-axis-codim12-verified-pool.json').read_bytes())['pool']
A=Path('binary425-D172-mixed-oblique-tangent.log')
C=[]
for line in A.read_text().splitlines():
 if not line.startswith('FEASIBLE '):continue
 _,i,s,_,nb=line.split();i,s,nb=map(int,(i,s,nb));T=J[i]
 C.append((i,s,nb,T['source_id'],T['chart']))
# Diverse source/coordinate first, with marginally low affine nullity as tiebreaker.
Q=collections.defaultdict(list)
for c in sorted(C,key=lambda r:(r[2],r[3],r[0])):Q[(c[3],tuple(c[4]))].append(c)
D=[]
while Q:
 for k in list(sorted(Q)):
   D.append(Q[k].pop(0))
   if not Q[k]:del Q[k]
print('feasible candidates currently',len(D),'range',lo,hi,flush=True)
B=[]
path=Path(f'binary425-D172-near-candidate-sat-{lo}-{hi}.jsonl')
t0=time.time()
with path.open('w')as f:
 for j,(i,s,nb,src,flag)in enumerate(D[lo:hi],lo):
   T=list(map(tuple,J[i]['terms']));assert calc(T)==target
   z=sat_for(T,s,f'binary425-D172-oblique-{lo}-{hi}-current',2.5)
   assert z['linear_span_solvable'],(j,i,s)
   z.update({'order':j,'state':i,'catalog_source':src,'flag':flag,'global_nullity':nb})
   print(json.dumps(z,separators=(',',':')),file=f,flush=True)
   B.append(z.get('status'))
   if 'terms'in z:
      Path('binary425-D172-BINARY-RANK32-TANGENT-EXACT.json').write_text(json.dumps({'shape':[4,2,5],'input':J[i],'result':z},indent=2)+'\n')
      print('EXACT RANK',z['rank'],'state',i,'slot',s,'elapsed',time.time()-t0,flush=True);break
   if j%35==34:print('tested',j+1,'statuses',collections.Counter(B),'time',time.time()-t0,flush=True)
else0=collections.Counter(B);print('finished',else0,time.time()-t0,flush=True)
