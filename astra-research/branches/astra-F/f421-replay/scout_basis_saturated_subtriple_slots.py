from pathlib import Path
from itertools import combinations
from functools import reduce
from operator import xor
from collections import Counter
import json
P=Path(__file__).parent
T=json.loads((P/'residual16_binary_exact_projection.json').read_text())['projected_tensor_row_bits']
def span(B):
 R=[0]
 for x in B:R+= [y^x for y in R]
 return R
def basis(S):
 d={}
 for v in S:
    w=v
    while w:
      b=w.bit_length()-1
      if b not in d:d[b]=w;break
      w^=d[b]
 return list(d.values())
def orth(B):
 return [i for i in range(1,256) if all((i&j).bit_count()%2==0 for j in B)]
def rank_K(B):
 d=len(B);p=(d-1)//2
 F=[[reduce(xor,[T[i][j] for i in range(8)if b>>i&1],0)for j in range(8)]for b in B]
 bins={s:i for i,s in enumerate(c for c in range(1<<d)if c.bit_count()==p)}
 K=[]
 for s in range(1<<d):
    if s.bit_count()!=p+1:continue
    for j in range(8):
      K.append(sum(F[i][j]<<(8*bins[s^(1<<i)])for i in range(d)if s>>i&1))
 return len(basis(K))
S=[1,2,16,32,65,69,88,152];print('basis',S)
for cap in (15,16):
 bad=set();hist=Counter();N={}
 for d in (3,5):
    for B in combinations(S,d):
      A=basis(orth(B)); r=rank_K(A);p=len(A);cost=(r+({3:2,5:6}[p])-1)//{3:2,5:6}[p]
      hist[d,cost]+=1
      slack=cap-d-cost
      assert slack>=0
      if not slack:bad.update(span(B))
      N[tuple(sorted(span(B)))]=slack
 good=[]
 for x in range(1,256):
    if x in bad:continue
    ok=True
    for d in (2,4):
      for B0 in combinations(S,d):
        B=list(B0)+[x]
        if len(set(span(B)))!=2**(d+1):continue
        A=basis(orth(B)); r=rank_K(A);p=len(A);cost=(r+({3:2,5:6}[p])-1)//{3:2,5:6}[p]
        if cost+d+1>cap:ok=False;break
      if not ok:break
    if ok:good.append(x)
 print('cap',cap,'covectors prohibited',len(bad),'good',good,'hist',hist)

