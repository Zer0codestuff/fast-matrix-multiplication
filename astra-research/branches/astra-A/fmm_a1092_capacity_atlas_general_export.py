"""Generate exact monotone projections for a chosen native packet and exterior ceiling."""
import argparse,json,glob
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--index',type=int,required=True);p.add_argument('--exterior',type=int,default=3);p.add_argument('--tag',required=True);a=p.parse_args()
A=json.load(open('FMM-A1002-projection-koszul-cuts-e3-offset0.json'))
C=A[a.index] if a.index<len(A) else json.load(open(f'FMM-A1002-projection-koszul-cuts-e3-offset{a.index}.json'))[0]
h=C['helpers'];D=next(x for x in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))if x['helpers']==h)
n=len(D['lines']);cue=a.exterior;cap=18-cue;full=(1<<n)-1
def mask(g):return sum(1<<j for j in g)
def norm(g):return tuple(sorted(set((M,t)for M,t in g if M and t<=cap)))
cl={norm([(mask(z['sup']),z['rank']-cue)])for z in C['cuts']if z['rank']>cue}
learn=[]
for f in glob.glob(f'FMM-A1093-geometry-{a.index}-{cue}-*.json'):
 for z in json.load(open(f)):
    assert z['helpers']==h
    learn+=z['proofs']
for p in learn:
    w=[(mask(C['cuts'][j]['sup']),C['cuts'][j]['rank']-cue+1)for j in p['tight']]
    if p['group']<n:
        w.append((full^(1<<p['group']),cap-p['dimension_upper']))
    if any(v<=0 for _,v in w):continue
    cl.add(norm(w))
t=f'FMM-A1092-capacity-{a.index}-{cue}-{a.tag}.txt'
with Path(t).open('x')as file:
    print(1,file=file);print(n,len(cl),*h,file=file)
    for g in sorted(cl): print(len(g),*(p for x in g for p in x),file=file)
print(h,'n',n,'exterior',cue,'capacity',cap,'constraints',len(cl),'geometry',len(learn),'file',t,flush=True)
