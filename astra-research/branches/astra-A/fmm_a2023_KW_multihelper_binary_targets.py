"""A2023: concrete KW 3/4-helper binary residuals past the certified shell."""
from collections import Counter
import json
from pathlib import Path
from fmm_a2017_KW25_binary_pin_frontier import enc,pin
from fmm_a2018_KW25_binary_full_shell import tensor,compact,test
from fmm_a1823_affine_near_block_koszul_robustness import decode
from fmm_a1776_external_anchor_stopping_sets import frame

def main():
 S,*_=frame();S=list(map(enc,S))
 Z=json.load(open('FMM-A2000-KW-A1538-aligned-localized-core-result.json'));K=[[enc([decode(w)for w in f])for f in Z[k]]for k in('core_original','core_new')]
 A=json.load(open('FMM-A2022-KW-3-and-4-neighbor-binary-frontier-result.json'))
 O=[]
 for row in A:
  R=[];P=Counter();Cache={};short=[]
  for I in row['stops']:
   C=[]
   for u in range(2):
    F=K[u]+[S[i]for i in I];p,G=pin(F);V,d=compact(tensor([F[x]for x in G]))
    z=(d,len(G),frozenset(V))
    if z not in Cache:Cache[z]=test(V,d,len(G))
    pr=Cache[z];C.append(dict(chart=u,pins=p,rest=G,shape=d,proof=pr))
    if pr:break
   R.append(dict(I=I,charts=C))
   if C[-1]['proof']:P['certified']+=1
   else:
    P['open']+=1
    m=min(len(x['rest'])for x in C)
    P[f'r={m}']+=1
    if m<=12:short.append(I)
  print(row['size'],P,'short',short,'core tests',len(Cache),flush=True)
  O.append(dict(size=row['size'],stats=P,records=R,shortest=short))
 with Path('FMM-A2023-KW-3-and-4-neighbor-binary-targets-result.json').open('x')as file:json.dump(O,file,indent=2)
if __name__=='__main__':main()
