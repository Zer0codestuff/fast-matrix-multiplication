"""Expand matched comparison by header-checked rational schemes present on this Mac."""
from pathlib import Path
import gzip,subprocess,json,hashlib
from itertools import combinations_with_replacement
here=Path(__file__).parent.resolve(); root=here.parents[2]
assert root.name=='fmm'; t={}; leaves={}
for f in root.rglob('*.txt.gz'):
 try:
  with gzip.open(f,'rb') as z: h=z.readline(120).split()
  if len(h)!=5 or h[0]!=b'FMMQ1':continue
  a,b,c,r=map(int,h[1:]);s=tuple(sorted((a,b,c)))
  if 0<min(s) and max(s)<=96 and r>0 and (s not in leaves or leaves[s][0]>r):leaves[s]=(r,str(f.relative_to(root)))
 except (OSError,ValueError):continue
# Also directly available small seeds in the owners' old public numeric source caches.
D=here.parent/'astra-D'; E=here.parent/'astra-E'; six=here.parent/'astra-six-composition'
for d in (D/'audit_E_F12_homogeneous_cap96.txt',E/'E48-rank-table-expanded_astra-adaptive-cap96.txt',E/'F05-BROAD-UNGROUPED-TABLE-cap96.txt'):
 for s,v in zip(combinations_with_replacement(range(1,97),3),map(int,d.read_text().split()),strict=True):t[s]=min(t.get(s,v),v)
for d in E.glob('*PORTFOLIO*cap96.json'):
 for u in json.loads(d.read_text()).get('results',[]):
  q=u.get('sorted_shape') or u.get('shape') or u.get('actual_shape');r=u.get('rank')
  if isinstance(q,list) and len(q)==3 and type(r)==int:s=tuple(sorted(q));t[s]=min(t.get(s,r),r)
for l in (here/'matched.tsv').read_text().splitlines():
 a,b,c,r,_=map(int,l.split());s=(a,b,c);t[s]=min(t.get(s,r),r)
for s,(r,_) in leaves.items():t[s]=min(t.get(s,r),r)
for name,rows in [('fresh96',t),('explicit96',{s:r for s,(r,_) in leaves.items()})]:
 data=''.join('%d %d %d %d 1\n'%(*s,r) for s,r in rows.items()); f=subprocess.run([str(here/'close_local'),'96','pad','allranks'],input=data,text=True,capture_output=True,check=True);
 (here/(name+'.tsv')).write_text(''.join(f'{a}\t{b}\t{c}\t{r}\t0\n' for a,b,c,r in json.loads(f.stdout)))
(here/'explicit_headers.json').write_text(json.dumps([[*s,r,p] for s,(r,p) in sorted(leaves.items())],indent=1)+'\n');print('FMMQ1 shapes:',len(leaves))
