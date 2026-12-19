from binary312_trade_census import bits,load_all,N,exact,target
from pathlib import Path
import json
T=load_all()[0];assert exact(T)==target
P={};S={}
for a in range(1,512):
    L=[0]*7
    for i,(*_,x) in enumerate(T):
      z=0
      for j in bits(a):z^=(x>>(7*j))&127
      for j in bits(z):L[j]|=1<<i
    b=z=0
    for q in range(1,128):
      j=(q&-q).bit_length()-1;b^=1<<j;z^=L[j];v=z.bit_count()
      if v>48:continue
      h=sum(b<<(7*i) for i in bits(a));P[h]=z
      if v<=11:S[h]=z
for l in Path('binary312_A255_rank2_contractions_axis2_cap28.txt').read_text().splitlines():
    a,c,b,d,w,*u=map(int,l.split())
    if w>18:continue
    M=sum(z<<(64*i) for i,z in enumerate(u))
    h=sum(a<<(7*i) for i in bits(b))^sum(c<<(7*i) for i in bits(d))
    S[h]=M
for r in (3,4):
 for a,b,h in json.loads(Path(f'binary312_A255_rank{r}_candidates_result.json').read_text()):
    M=int(h,16)
    if M.bit_count()>7*r+4:continue
    k=0
    for x,y in zip(a,b,strict=True):k^=sum(y<<(7*i) for i in bits(x))
    S[k]=M
def wr(h,s):return ' '.join(map(str,[h,*[(s>>(64*i))&((1<<64)-1)for i in range(5)]]))
print(len(P),len(S));print('\n'.join(wr(x,z)for x,z in P.items()));print('\n'.join(wr(x,z)for x,z in S.items()))
