"""Build a second, stronger pinned cost table without mutating earlier work."""
from pathlib import Path
from itertools import combinations_with_replacement
import json,subprocess
HERE=Path(__file__).resolve().parent; BASE=HERE.parent
P=BASE/'astra-six-composition/with_new_64.base.tsv'
D=BASE/'astra-D'; E=BASE/'astra-E'
T={}; src=[]
def fee(k,v):
 k=tuple(sorted(k));T[k]=min(T.get(k,10**9),int(v))
for row in P.read_text().splitlines():
 a,b,c,r,_=map(int,row.split());fee((a,b,c),r)
for path in [D/'audit_E_F12_homogeneous_cap96.txt',E/'E48-rank-table-expanded_astra-adaptive-cap96.txt',E/'F05-BROAD-UNGROUPED-TABLE-cap96.txt']:
 for k,v in zip(combinations_with_replacement(range(1,97),3),map(int,path.read_text().split()),strict=True):fee(k,v)
 src.append(path.name)
for path in sorted(E.glob('*PORTFOLIO*cap96.json')):
 for row in json.loads(path.read_text()).get('results',[]):
  k=row.get('sorted_shape') or row.get('shape') or row.get('actual_shape');r=row.get('rank');
  if isinstance(k,list) and len(k)==3 and type(r)==int:fee(k,r)
 src.append(path.name)
for row in [(46,57,86,97114),(46,57,84,96023),(46,82,92,140713),(49,84,96,153610),(32,57,64,52500),(32,48,58,41260),(12,67,68,27393),(12,72,74,31291)]:fee(row[:3],row[3])
for fp in ['audit_D51_integer-closure-after-round2-cap48.txt']:
 path=D/fp
 for k,v in zip(combinations_with_replacement(range(1,49),3),map(int,path.read_text().split()),strict=True):fee(k,v)
 src.append(fp)
rows=''.join('%d %d %d %d 1\n'%(*k,v) for k,v in T.items());rs=subprocess.run([str(HERE/'close_local'),'96','pad','allranks'],input=rows,text=True,capture_output=True,check=True)
(HERE/'matched.tsv').write_text(''.join(f'{a}\t{b}\t{c}\t{r}\t0\n' for a,b,c,r in json.loads(rs.stdout) if c<=64));print(src,flush=True)
