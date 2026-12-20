#!/usr/bin/env python3
"""Build a checked new bridge wave, or reconcile complete raw rank-three anchor logs."""
import argparse,json
from collections import Counter
from pathlib import Path
P=Path('.')
def inputs(stem):
 return P/f'{stem}.txt',P/f'{stem}.log'
def recon(stems,out):
 C=Counter();L=[];A={}
 for s in stems:
  p,q=inputs(s)
  for raw in p.open():
   x=raw.split();assert len(x)==9,(str(p),x)
   a,b=map(int,x[:2]);C[a,b]+=1;L.append(raw)
  for l in q.open():
   t=l.split()
   if t and t[0]=='anchor' and t[-1]=='1':
    a,b=map(int,t[1:3])
    assert (a,b) not in A,(a,b)
    A[a,b]=(int(t[t.index('distinct')+1]),l)
 assert set(C)<={k for k in A}
 for k,(n,q) in A.items():assert C[k]==n,(k,C[k],n)
 p,q=inputs(out)
 p.write_text(''.join(L));q.write_text(''.join(x[1] for x in A.values()))
 print('reconciled',len(A),sum(C.values()))
def select(a):
 known=set()
 for l in (P/f'{a.prior}.log').open():
  t=l.split()
  if t and t[0]=='anchor' and t[-1]=='1':known.add(tuple(map(int,t[1:3])))
 def k(a,b):return sum(a<<(4*j) for j in range(4) if b>>j&1)
 F=[tuple(map(int,l.split())) for l in (P/'strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read_text().splitlines()[:7]]
 Z={(k(A,a),k(B,b)) for A,B,C in F for a in range(1,16) for b in range(1,16)}
 D=json.loads((P/'strassen_nested_quota3_eight_coloop_summary.json').read_text())
 no_coloop={tuple(t[0]) for t in D['reps'] if not t[2]}
 old=set()
 for l in (P/'strassen_nested_quota3_eight_square_pairs110_m0.txt').open():
  if l.startswith('profile '):old.add(tuple(map(int,l.split()[1:8])))
 if a.coverage:
  for t in json.loads(Path(a.coverage).read_text())['orbits'].values():
   if t['closed_d1'] and t['closed_d2']:old.add(tuple(t['footprint']))
 profiles=[];s=None;ok=False
 for l in Path(a.catalogue).open():
  tag,*t=l.split()
  if tag=='profile':
   masks=tuple(map(int,t[:7]));w,r,c=map(int,t[7:])
   ok=masks in no_coloop and masks not in old and c<=a.cap
   if ok:
    s=(c,l,[],w,r)
    profiles.append(s)
  elif ok:s[2].append(l)
 profiles.sort(key=lambda y:(y[0],y[1]))
 with open(a.out+'.txt','w') as F:
  A=set()
  for c,l,R,w,r in profiles:
   assert c==len(R);F.write(l);F.writelines(R)
   for l in R:A.add(tuple(map(int,l.split()[1:3])))
 Q=A-known-Z
 Path(a.out+'.in').write_text(''.join(f'{a} {b}\n' for a,b in sorted(Q)))
 print('profiles',len(profiles),'weights',sum(t[3] for t in profiles),'anchors',len(A),'extra nonzero',len(Q))
if __name__=='__main__':
 p=argparse.ArgumentParser()
 p.add_argument('--catalogue');p.add_argument('--coverage');p.add_argument('--prior');p.add_argument('--cap',type=int,default=225)
 p.add_argument('--out',required=True);p.add_argument('--reconcile',nargs='*')
 a=p.parse_args()
 if a.reconcile:recon(a.reconcile,a.out)
 else:select(a)
