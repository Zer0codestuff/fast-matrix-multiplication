"""Specific 9x7 MM contractions, generated as near rank-2+rank-2 pencils."""
from pathlib import Path
import json
from argparse import ArgumentParser

def run(opt):
 Q=[]
 for l in opt.rank2.read_text().splitlines():
    a,c,b,d,w,*u=map(int,l.split())
    if w>opt.cap2:continue
    g=sum(z<<(64*i) for i,z in enumerate(u))
    p=(b,d);q=(a,c)
    hl=sum(q[0]<<(7*i) for i in range(9) if (p[0]>>i)&1)^sum(q[1]<<(7*i) for i in range(9) if (p[1]>>i)&1)
    Q.append((p,q,g,hl,w,{b,d,b^d},{a,c,a^c}))
 print('parents',len(Q),flush=True)
 O={}
 for i,(p,q,g,h,n,A,B) in enumerate(Q):
    for j in range(i):
      r,s,z,c,w,X,Y=Q[j]
      if n+w<28 or abs(n-w)>opt.cap4:continue
      S=g^z
      if S.bit_count()>opt.cap4 or A&X or B&Y:continue
      key=c^h
      O[key]=(p+r,q+s,hex(S))
    if i%500==0:print(i,len(O),flush=True)
 print('exact',len(O),'minimum rank4 support',min((int(s,16).bit_count()for a,b,s in O.values()),default=None),flush=True)
 opt.output.write_text(json.dumps(list(O.values()),separators=(',',':'))+'\n')

if __name__=='__main__':
 P=ArgumentParser();P.add_argument('rank2',type=Path);P.add_argument('output',type=Path);P.add_argument('--cap2',type=int,default=28);P.add_argument('--cap4',type=int,default=38);run(P.parse_args())
