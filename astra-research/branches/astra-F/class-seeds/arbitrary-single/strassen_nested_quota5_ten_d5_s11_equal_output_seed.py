#!/usr/bin/env python3
"""All alternative rank-two factorizations for the equal-output doubled code373."""
from collections import Counter
import json
from strassen_nested_quota3_nine_code_utility import xor,bits
N='strassen_nested_quota5_ten_d5_s11'
D=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in')]
F=D[:7];G=[list(zip(row[::3],row[1::3],row[2::3])) for row in D[8:]]
def dy(a,b):return xor(a<<(4*j) for j in bits(b))
member={}
for e,(a,b,c) in enumerate(F):
 for g,Q in enumerate(G):
  for x,y,z in Q:
   P=dy(a,x),dy(b,y)
   if P not in member:member[P]=(e,0)
   f,w=member[P];assert f==e;member[P]=(e,w|(1<<g))
R=Counter();S=[]
for l in open(N+'_pair_options_m0.txt'):
 tag,*v=l.split();v=list(map(int,v))
 if tag=='profile':q=v[-2];continue
 if q not in (1,5):continue
 a,b,c,d,p,res,*V=v;assert res==0 and a!=c and b!=d
 T=(a,b^d),(a^c,d),(c,b^d),(a^c,b)
 E=[member[x] for x in T if x in member]
 for e,w in E:V[e]&=~w
 live=all(V)
 R[q,'input']+=1;R[q,'remaining']+=int(live)
 if live:S.append((q,a,b,c,d,p,V))
print({str(k):v for k,v in R.items()},'remaining endpoint rows',S)
json.dump({'stats':[(q,k,v) for (q,k),v in R.items()],'remaining':S},open(N+'_equal_output_seed_m0.json','w'))
