"""Find real pair-span contacts inside two-helper enlarged native rectangles over F2."""
import json,itertools,collections,argparse,time
p=argparse.ArgumentParser();p.add_argument('block',type=int);p.add_argument('axis',type=int);p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
G=next(V for V in json.load(open('FMM-A693-dyad-one-wing-independent-bit.json'))if [V['block'],V['free_axis']]==[a.block,a.axis])
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));s,t=['uvw'[i]for i in range(3)if i!=a.axis]
d,e=G['projected_pair_dims'];T=G['reduced_anchor_pair_factors'];m=len(T)
def mask(X):return sum(1<<j for j in X)
def bits(x):
 while x:
  z=x&-x;yield z.bit_length()-1;x^=z
def pair(u,v):return sum(v<<(i*e)for i in bits(u))
def xsum(G):
 x=0
 for u in G:x^=u
 return x
def reduce2(x,R):
 for v in R:
  h=v.bit_length()-1
  if x>>h&1:x^=v
 return x
def basis2(u,v):
 if u<v:u,v=v,u
 if v>>(u.bit_length()-1)&1:v^=u
 assert v
 return u,v
def rrank(x):
 H={}
 for i in range(d):
  w=(x>>(i*e))&((1<<e)-1)
  while w:
   j=w.bit_length()-1
   if j not in H:H[j]=w;break
   w^=H[j]
 return len(H)
H=[];F={}
for h,u,v in T:
 u,v=mask(u),mask(v);A=mask(i for i,w in enumerate(O[s][h])if w%2);B=mask(i for i,w in enumerate(O[t][h])if w%2)
 H.append((h,u,v,A,B));x=pair(u,v);c=1<<h
 while x:
  j=x.bit_length()-1
  if j not in F:F[j]=(x,c);break
  y,b=F[j];x^=y;c^=b
 assert x
def rem(x):
 h=0
 # Iterate only pivot variables hit, not the whole stem.
 v=x&P
 while v:
  j=v.bit_length()-1;w,c=F[j];x^=w;h^=c;v=x&P
 return x,h
P=mask(F);H0={h:(u,v,A,B)for h,u,v,A,B in H}
R=[];Z=collections.Counter();RR=collections.Counter();D=False;t0=time.monotonic();tests=0;proj=0;real=0
for i,X in enumerate(H):
 if time.monotonic()-t0>a.seconds:D=True;break
 h,u,v,A,B=X
 for k,x,y,C,D0 in H[i+1:]:
  if u==x or v==y:continue
  tests+=1
  b0,b1=rem(pair(u,y)),rem(pair(x,v))
  grades=[]
  if not b0[0]:grades.append((1,b0[1]))
  if not b1[0]:grades.append((2,b1[1]))
  if b0[0]==b1[0]:grades.append((3,b0[1]^b1[1]))
  if not grades:continue
  U=basis2(u,x);V=basis2(v,y)
  for state,f in grades:
   proj+=1;Z[state]+=1
   y0=f&~((1<<h)|(1<<k))
   assert y0
   data=[H0[j]for j in bits(y0)]
   if xsum(pair(reduce2(z,U),B0)for z,w,A0,B0 in data):continue
   if xsum(pair(A0,reduce2(w,V))for z,w,A0,B0 in data):continue
   y1=xsum(pair(A0,B0)for z,w,A0,B0 in data)
   r=rrank(y1);real+=1;RR[r]+=1
   R.append(dict(helpers=[h,k],mixed_grade_mask=state,frozen_anchor_support=list(bits(y0)),physical_pair_rank=r,raw_dyad_hex=hex(y1)))
print(a.block,a.axis,'pairs',tests,'projected records',proj,dict(Z),'real in whole rectangle',real,dict(RR),'timed out',D,flush=True)
with open(f'FMM-A715-two-helper-rectangle-block{a.block}-axis{a.axis}.json','x')as file:json.dump(dict(tests=tests,projected=proj,real=R,timed_out=D),file,separators=(',',':'));file.write('\n')
