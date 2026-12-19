"""Finite exhaustive scan of native 14-dyad cards for the two 3-bridge tree shapes."""
from pathlib import Path
from itertools import product,combinations,permutations
from collections import Counter,defaultdict
import json,subprocess,sys,time,argparse

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=5);p.add_argument('--cap',type=int,default=420);p.add_argument('--free-tails',action='store_true');p.add_argument('--maxcases',type=int,default=600);a=p.parse_args();T=json.loads(a.source.read_bytes())['cores'][3]['canonical_slots'];D=defaultdict(list);V=[t[1]for t in T]+[0];
 for i,j in combinations(range(16),2):D[V[i]^V[j]].append([i,j]);
 assert len(D)==102 and Counter(map(len,D.values()))=={1:84,2:18};root=a.out.with_suffix('');root.mkdir(exist_ok=True);C=[];start=time.monotonic()
 for x,J in sorted(D.items(),key=lambda z:(len(z[1]),z[0])):
  for s in ('star','path'):
   for P in product(range(len(J)),repeat=4):
    if s=='star' and P[:3]!=tuple(sorted(P[:3])) or s=='path' and P>P[::-1]:continue
    C.append((x,s,P));
 assert len(C)==492
 F=[]
 for j,(x,s,P) in enumerate(C):
  if j>=a.maxcases or time.monotonic()-start>a.cap:break
  ps=''.join(map(str,P));h=root/f'x{x:03d}-{s}-{ps}.json';
  if not h.exists():
   args=[sys.executable,'-B','fmm_a489_three_bridge_all_native_pair_cards_sat.py',str(a.source),str(h),'--x',str(x),'--shape',s,'--select',ps,'--seconds',str(a.seconds),'--drop-cnf']
   if a.free_tails:args.append('--free-tails')
   c=subprocess.run(args,capture_output=True,text=True,timeout=a.seconds+12,check=True);
  d=json.loads(h.read_bytes());assert d['output_x']==x and d['shape']==s and tuple(d['selectors'])==P and d['free_tails']==a.free_tails;F.append([x,s,P,d['status'],d['cnf_sha256'],str(h)]);
  if j%35==34 or d['status']!='unsat':print(j+1,Counter(c[3]for c in F),'elapsed',round(time.monotonic()-start,1),flush=True)
  if d['status']=='sat':break
 S=Counter(q[3]for q in F);print('DONE',len(F),len(C),S,'elapsed',round(time.monotonic()-start,1),flush=True)
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),free_tails=a.free_tails,expected=len(C),results=F,status=S,scope='Each of 102 output directions has one or two of the 120 unordered omitted dyad pairs. Full tuple choice across four blocks; quotient only by leaf permutations of the star or reversal of the path, symmetries of the coupled tensor.'),f,separators=(',',':'));f.write('\n')
if __name__=='__main__':main()
