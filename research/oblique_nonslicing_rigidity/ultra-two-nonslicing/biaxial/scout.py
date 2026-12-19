"""Candidate shapes for simultaneous two-axis row and column sketches.
Use only explicitly verified local seeds as candidates.
"""
from pathlib import Path
from itertools import permutations
import csv,json,sys
p=Path(__file__).resolve().parent; lane=p.parent; project=lane.parents[2]
T={tuple(z[:3]):z[3] for l in (lane/'fresh96.tsv').read_text().splitlines() if (z:=list(map(int,l.split())))}
T0={tuple(z[:3]):z[3] for l in (lane/'matched.tsv').read_text().splitlines() if (z:=list(map(int,l.split())))}
for l in csv.DictReader((lane/'coded-evidence/single_verified_leaf_portfolio.csv').open()):
 q=tuple(map(int,l['target'].split('x')));T[q]=min(T[q],int(l['upper']))
for l in csv.DictReader((lane/'coded96-scout.tsv').open(),delimiter='\t'):
 q=tuple(map(int,(l['a'],l['b'],l['c'])));T[q]=min(T[q],int(l['fee']))
T1=[]
for row in csv.DictReader((project/'results.csv').open()):
 sh=tuple(map(int,row['format'].split('x')));r=int(row['products']);assert row['violations']=='0';f=project/'schemes'/f'{row["format"]}_m{r}_Q.txt.gz';T1.append((sh,r,str(f.relative_to(project))))
T1.extend([((3,3,6),40,'astra-research/branches/astra-E/3x3x6_m40_Q_F135-Smirnov40.txt.gz'),((3,8,9),160,'astra-research/branches/ultra-two-nonslicing/coded-evidence/8x3x9_m160_Q.txt.gz')])

rows={}
for shape,price,path in T1:
 for a,s,c in sorted(set(permutations(shape))):
  for m in range(a+1, 97):
   for p in range(c+1,97):
    if m*c>p*a*6 or p*a>m*c*6:continue
    q=tuple(sorted((m,s,p)));D=a*c;N=m*p;L=(N+D-1)//D
    if L>10:continue
    while L*D-max(0,2*a-m)*max(0,2*c-p)*(L//2)<N:L+=1
    if L<2 or L*price>=T[q]:continue
    f=(m,p,a,c,L);value=[T[q]-L*price,q,m,s,p,a,c,L,price,path]
    if f not in rows or rows[f][0]<value[0]:rows[f]=value
out=sorted(rows.values(),key=lambda z:-z[0]);print(json.dumps(out,indent=2));
