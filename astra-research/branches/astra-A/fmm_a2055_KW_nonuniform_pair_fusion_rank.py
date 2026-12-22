"""A2055: actual residuals of the 72 nontrivial exact one-plus fusions."""
from pathlib import Path
from itertools import product
from collections import Counter
import json
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2017_KW25_binary_pin_frontier import enc,pin
from fmm_a2018_KW25_binary_full_shell import tensor,compact,check
from fmm_a2003_aligned_packet_single_neighbors import reduce,lower

def main():
 p,F=next(load());Z=json.load(open('FMM-A2052-KW-nonuniform-all-field-flip-certificate-result.json'));assert p==Z['source']
 P=Z['packets'];A=json.load(open('FMM-A2054-KW-nonuniform-pair-fusion-result.json'))['nontrivial']
 I={tuple(o['packets']):o['n']for o in A};R=[]
 for W,n in sorted(I.items(),key=lambda z:(z[1],z[0])):
  J=sorted(set(k for i in W for k in P[i]));assert len(J)==n
  H=[F[i]for i in J];B=list(map(enc,H));Q,W0=pin(B)
  V,d=compact(tensor([B[j]for j in W0]));r=len(W0)
  t=check(V,d,r)if r else ['all pins']
  f=dict(packets=W,products=J,r=n,pins=Q,rest=W0,d=d,local_r=r,proof=t);R.append(f)
  if not t:print('open',W,n,r,d,flush=True)
 C=Counter((x['r'],bool(x['proof']))for x in R);print(sorted(C.items()),flush=True)
 with Path('FMM-A2055-KW-nonuniform-pair-fusion-rank-result.json').open('x')as file:json.dump(dict(source=p,results=R,counts=[[list(k),v]for k,v in sorted(C.items())]),file,indent=2)
if __name__=='__main__':main()
