"""Specific 9x7 MM contractions, generated as near rank-1+rank-2 pencils."""
from pathlib import Path
import json
from argparse import ArgumentParser
from binary312_trade_census import bits,load_all,N,exact,target

def run(opt):
 T=load_all()[0];assert exact(T)==target
 P=[]
 for a in range(1,512):
    L=[0]*7
    for i,(*_,x) in enumerate(T):
      z=0
      for j in bits(a):z^=(x>>(7*j))&127
      for j in bits(z):L[j]|=1<<i
    b=z=0
    for q in range(1,128):
      j=(q&-q).bit_length()-1;b^=1<<j;z^=L[j]
      n=z.bit_count()
      if n<=opt.cap1:P.append((a,b,z,n))
 Q=[]
 for l in opt.rank2.read_text().splitlines():
    a,c,b,d,w,*u=map(int,l.split())
    if w>opt.cap2:continue
    g=sum(z<<(64*i) for i,z in enumerate(u))
    p=(b,d);q=(a,c)
    hl=sum(q[0]<<(7*i) for i in bits(p[0]))^sum(q[1]<<(7*i) for i in bits(p[1]))
    Q.append((p,q,g,hl,w))
 print('parents',len(P),len(Q),flush=True)
 O={}
 for i,(a,b,g,n) in enumerate(P):
    h=sum(b<<(7*j) for j in bits(a))
    for (x,y),(u,v),z,c,w in Q:
      if n+w<21 or abs(n-w)>opt.cap3:continue
      s=g^z
      if s.bit_count()>opt.cap3:continue
      if a in (x,y,x^y) or b in (u,v,u^v):continue
      key=c^h
      O[key]=((x,y,a),(u,v,b),hex(s))
    if i%100==0:print(i,len(O),flush=True)
 print('exact',len(O),'minimum rank3 support',min(int(s,16).bit_count()for a,b,s in O.values()),flush=True)
 opt.output.write_text(json.dumps(list(O.values()),separators=(',',':'))+'\n')

if __name__=='__main__':
 P=ArgumentParser();P.add_argument('rank2',type=Path);P.add_argument('output',type=Path);P.add_argument('--cap1',type=int,default=40);P.add_argument('--cap2',type=int,default=36);P.add_argument('--cap3',type=int,default=41);run(P.parse_args())
