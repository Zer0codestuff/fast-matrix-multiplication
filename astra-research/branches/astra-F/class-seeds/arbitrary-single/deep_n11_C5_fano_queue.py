#!/usr/bin/env python3
"""Exact concise/disjoint replacement tests for the C5 radius-11 frontier."""
from deep_n10_C5_fano_queue import *
from pair49_n14_low_two_step import scan
import argparse

def main(args):
 F=json.loads((H/'deep_removals_types_C5_n11_orbits_fast.json').read_text());S=read('C5')
 J=H/'deep_n11_C5_fano.jsonl';done=set()
 if J.exists():
  for l in J.read_text().splitlines():
   try:d=json.loads(l)
   except json.JSONDecodeError:continue
   if d['status']=='complete':done.add(d['type'])
 U={}
 for l in (H/'deep_n11_fast_min_C5.journal.jsonl').read_text().splitlines():
   try:d=json.loads(l)
   except json.JSONDecodeError:continue
   i=d['type']
   if d['decompositions']==[[list(x) for x in sorted(map(tuple,F[i]['terms']))]]:U[i]=d
 I=sorted([i for i in U if i not in done and (not args.ids or i in args.ids)],key=lambda i:(-len(F[i]['masks']),i))
 if args.top:I=I[:args.top]
 for i in I:
   D=F[i];T=D['terms'];R=D['rank_type'];M=max(R);assert M==9
   t0=time.monotonic();L=[scan(T,R,m,12) for m in range(3)];A=[sorted(u for u,b in q.items() if b[0]<12) for q in L]
   reason=None;records=[]
   if any(len(system_cols(x))<R[m] or (len(x)<12 and all(h[0]>=11 for h in L[m].values())) for m,x in enumerate(A)):
       reason='directions';ok='complete'
   else:
     m=min((m for m in range(3) if R[m]==M),key=lambda m:spectral_score(T,R,m,A));a,b=(m+1)%3,(m+2)%3
     inp=' '.join(map(str,[z for x in T for z in x]+[z for k in (a,b,m) for z in (len(A[k]),*A[k])]))+chr(10)
     cmd=[str(H/'deep_local_fano_signal128.run'),*map(str,(m,R[a],R[b],R[m],12,len(T),0)),'filters']
     try:p=subprocess.run(cmd,input=inp,encoding='utf-8',capture_output=True,timeout=args.seconds)
     except subprocess.TimeoutExpired:p=None
     if p is None:ok='timeout';reason='time limit'
     elif p.returncode==4:ok='unsupported';reason=p.stderr
     else:
       p.check_returncode();X=p.stdout.splitlines();assert X[-1].startswith('summary ')
       reason=X[-1];ok='complete'
       for l in X:
         if not l.startswith('NEW '):continue
         v=list(map(int,l.split()[1:]));X0=[tuple(v[j:j+3]) for j in range(0,len(v),3)]
         assert len(X0)==12 and not set(X0).intersection(map(tuple,T)) and xor_words(rank1(*x,R) for x in X0)==xor_words(rank1(*x,R) for x in T)
         records.append(X0)
   result={'type':i,'status':ok,'summary':reason,'masks':len(D['masks']),'shape':R,'local_binary':records,'projection_allowed':list(map(len,A))}
   # Emit exact local factor certificates, even before larger ambient mod4 lifts are pursued.
   with J.open('a') as f:print(json.dumps(result,separators=(',',':')),file=f,flush=True)
   print(i,R,len(D['masks']),ok,reason,'binary',len(records),'time',round(time.monotonic()-t0,3),flush=True)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--ids',nargs='*',type=int);p.add_argument('--top',type=int,default=10);p.add_argument('--seconds',type=int,default=35);main(p.parse_args())
