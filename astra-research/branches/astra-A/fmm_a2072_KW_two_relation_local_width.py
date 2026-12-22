"""A2072: actual tensor rank, not just matrix-inequality certificates,
for all unclosed short two-coefficient relation supports."""
from pathlib import Path
from collections import Counter
import json
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2017_KW25_binary_pin_frontier import enc,pin
from fmm_a2018_KW25_binary_full_shell import tensor,compact,check

def main():
 p,F=next(load());F=list(map(enc,F))
 A=json.load(open('FMM-A2070-KW-two-relation-balanced-rank-sieve-result.json'))
 H={}
 for row in A:
  for x in row['remaining']:
   I=tuple(sorted(set(i for V in x['indices']for i in V)))
   H.setdefault(I,[]).append([row['axis'],x['group_ids'],x['type'],x['lower']])
 R=[];count=Counter();Cache={}
 for I,W in sorted(H.items(),key=lambda z:len(z[0])):
  V=[F[i]for i in I];walk,J=pin(V);F0=[V[i]for i in J]
  T,d=compact(tensor(F0));r=len(J);sig=d,r,frozenset(T)
  if sig not in Cache:Cache[sig]=check(T,d,r)if r else ['all pins']
  q=Cache[sig];count[len(I),bool(q)]+=1
  R.append(dict(I=I,planes=W,pins=walk,rest=J,d=d,local_r=r,proof=q))
 print('supports',len(R),'distinct compacts',len(Cache),sorted(count.items()),flush=True)
 with Path('FMM-A2072-KW-two-relation-local-width-result.json').open('x')as file:json.dump(dict(source=p,rows=R,tally=[[list(k),v]for k,v in sorted(count.items())]),file,indent=2)
if __name__=='__main__':main()
