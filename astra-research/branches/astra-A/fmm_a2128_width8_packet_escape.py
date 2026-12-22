#!/usr/bin/env python3
'''Exact geometric audit of projected 153 width-8 archives.'''
from pathlib import Path
from itertools import product
import argparse,json
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2017_KW25_binary_pin_frontier import enc
from fmm_a2104_quad_five_singleton_exact import rank
from fmm_a2126_width8_schema_helper import projected_archive
from fmm_a2027_KW_nonuniform_sections import tensor

def main():
 p=argparse.ArgumentParser();p.add_argument('--prefix',default='FMM-A2126-width8-lifted-binary0');p.add_argument('--tag',default='scan0');Q=p.parse_args()
 K=json.load(open('FMM-A2052-KW-nonuniform-all-field-flip-certificate-result.json'));src,F=next(load());F=list(tuple(enc(v)) for v in F);P=K['packets'];Maps=[]
 for h in range(3):
  S={}
  for i,q in enumerate(P):
   G={0}
   for j in K['bases'][i][h][0]:
    z=F[q[j]][h];G|={v^z for v in G}
   for v in G-{0}:
    assert v not in S;S[v]=i
  Maps.append(S)
 W=[]
 for p in Path('.').glob(Q.prefix+'-*-cr*-new*.txt'):
  C,T,_,_,E=projected_archive(p);T=[(a,b,sum((w>>(6*i+j)&1)<<(6*j+i)for i,j in product(range(6),repeat=2))) for a,b,w in T if all((a,b,w))]
  assert tensor(T,6,6,6)=={(6*i+j,6*j+k):1<<(6*k+i)for i,j,k in product(range(6),repeat=3)}
  D=[]
  for x in T:
   t=[S.get(v,-1) for S,v in zip(Maps,x)]
   if t[0]<0 or t[0]!=t[1] or t[1]!=t[2]:D.append(x)
  dims=tuple(rank([t[h]for t in D])for h in range(3))
  W.append(dict(file=p.name,new_KW=len(set(T)-set(F)),cross=len(D),dims=dims,bridge=E['bridge'],width=len(T)))
 H=sorted(W,key=lambda z:(z['width']==153,z['cross'],min(z['dims']),z['bridge']),reverse=True)
 print('best packet escape',H[:15],flush=True);Path(f'FMM-A2128-{Q.tag}-width8-packet-escape-result.json').write_text(json.dumps(dict(source=src,rows=H),indent=2)+'\n')
if __name__=='__main__':main()
