"""Check every positive five-box identity independently by exhaustive cell occupancy."""
from pathlib import Path
from itertools import product
import json
here=Path(__file__).parent
T={tuple(row[:3]):row[3] for l in (here/'matched.tsv').read_text().splitlines() if (row:=list(map(int,l.split())))}
ans=[]
for l in (here/'matched_skew.tsv').read_text().splitlines()[1:]:
 m,n,p,old,cost,x,y,z=map(int,l.split())
 if cost>=old:continue
 assert T[m,n,p]==old
 boxes=[((0,m),(0,y),(0,z)),((0,x),(0,n),(z,p)),((x,m),(y,n),(0,p)),((0,x),(y,n),(0,z)),((x,m),(0,y),(z,p))];occup=set();fees=[]
 for box in boxes:
  ds=tuple(b-a for a,b in box);fees.append(T[tuple(sorted(ds))]);cells=set(product(*(range(a,b) for a,b in box)));assert occup.isdisjoint(cells);occup|=cells
 assert len(occup)==m*n*p and sum(fees)==cost
 ans.append(dict(shape=[m,n,p],cut=[x,y,z],baseline=old,composed=cost,fees=fees,trilinear_diagonal_terms=len(occup)))
assert len(ans)==7;print(json.dumps(ans,indent=2))
