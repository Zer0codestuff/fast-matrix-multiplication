"""Conservative fully constructive portfolio: repeat only an already explicitly verified leaf.
No unknown catalogue leaf participates in a result. The catalogue supplies comparisons only.
"""
from pathlib import Path
from itertools import permutations
from collections import Counter
import json,csv
here=Path(__file__).parent;lane=here.parent;root=lane.resolve().parents[2]
P=lane/'fresh96.tsv';table={tuple(row[:3]):row[3] for l in P.read_text().splitlines() if (row:=list(map(int,l.split())))}
T=[]
for row in csv.DictReader((root/'results.csv').open()):
 sh=tuple(map(int,row['format'].split('x')));r=int(row['products']);assert row['violations']=='0';f=root/'schemes'/f'{row["format"]}_m{r}_Q.txt.gz';assert f.is_file();T.append((sh,r,str(f.relative_to(root))))
f=root/'astra-research/branches/astra-E/3x3x6_m40_Q_F135-Smirnov40.txt.gz';T.append(((3,3,6),40,str(f.relative_to(root))))
live={};total=0
for shape,price,path in T:
 for x,s,r in sorted(set(permutations(shape))):
  for k in range(2,1+96//r):
   for m in range(x,97):
    if k*m%x:continue
    L=k*m//x;t=tuple(sorted((m,s,k*r)));v=price*L;total+=1
    if v>=table[t]:continue
    rec=(v,0 if L==k+1 else 1,(m,s,k*r),x,s,r,k,L,price,path)
    if t not in live or rec<live[t]:live[t]=rec
w=[]
for t,(v,_,ori,x,s,r,k,L,pr,p) in sorted(live.items()):w.append(dict(target='x'.join(map(str,t)),reference=table[t],upper=v,saved=table[t]-v,oriented='x'.join(map(str,ori)),leaf_oriented=f'{x}x{s}x{r}',data_symbols=k,calls=L,leaf_price=pr,encoder='parity' if L==k+1 else 'Vandermonde',leaf=p))
with (here/'single_verified_leaf_portfolio.csv').open('w',newline='')as f:
 o=csv.DictWriter(f,fieldnames=w[0]);o.writeheader();o.writerows(w)
print(json.dumps(dict(unique_leaf_sources=len(T),tested=total,distinct_targets=len(w),encoder_counts=dict(Counter(i['encoder']for i in w)),square_targets=[z for z in w if len(set(z['target'].split('x')))==1],largest=sorted(w,key=lambda z:-z['saved'])[:5]),indent=2))
