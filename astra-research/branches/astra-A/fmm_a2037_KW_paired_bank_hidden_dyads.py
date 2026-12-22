"""A2037: sliced detection of rank-one points hidden in exact 153 paired span.
A positive test is replayed as a full physical binary 6×6×6 formula.
"""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import product,combinations
import argparse,json,time
from fmm_a2035_KW_mixed_bank_152 import load
from fmm_a2027_KW_nonuniform_sections import dyad,tensor
from fmm_a1992_KW_rank153_F2_mod4_audit import inds

def basecols(D):
 Q={}
 for i,x in enumerate(D):
  n=1<<i
  while x:
   j=x.bit_length()-1
   if j not in Q:Q[j]=(x,n);break
   a,b=Q[j];x^=a;n^=b
  else:return None
 return Q

def search(F,h,side,tmax,extra):
 a,b=(h+1+side)%3,(h+2-side)%3
 N=len(F);Q=basecols([dyad(t[a],t[b])for t in F])
 assert Q is not None
 Z=sorted(Q.items(),reverse=True);n=36
 P=[]
 for i in range(n):
  V=[]
  for j in range(n):
   x=1<<(n*i+j);z=0
   for k,(u,v)in Z:
    if x>>k&1:x^=u;z^=v
   V.append((x<<N)^z)
  P.append(V)
 S=sorted(set(t[a]for t in F));U=set(S)
 for x,y in combinations(S,2):U.add(x^y)
 U.update(1<<j for j in range(36))
 if extra:
  # Extra directions from independently obtained exact neighboring tapes.
  X=set(extra);U.update(X)
  # All neighboring literal directions were added above; for this pilot
  # only mixed two-sums with a base A-line of support ≤ 3 are added.
  for u in X:
   for v in S:
    if v.bit_count()<=3 and u!=v:U.add(u^v)
 M=Counter();new=[];B=defaultdict(list)
 for i,t in enumerate(F):B[t[h]].append(i)
 same=[sum(1<<i for i in w)for w in B.values()if len(w)>=2]
 t0=time.monotonic();unit=(1<<N)-1;native={(f[a],f[b])for f in F};E=[]
 for x in sorted(U,key=lambda x:(x.bit_count(),x)):
  if time.monotonic()-t0>tmax:break
  if not x:continue
  C=[0]*n
  for i in inds(x):
   C=[u^v for u,v in zip(C,P[i])]
  J={};G=[];M['directions']+=1
  for j,z in enumerate(C):
   y=1<<j
   while z>>N:
    k=z.bit_length()-1
    if k not in J:J[k]=z,y;break
    u,v=J[k];z^=u;y^=v
   else:G.append((z,y))
  if not G:continue
  M['directions supporting dyad']+=1
  # All possible dyads u⊗v from the kernel. Count the new ones exactly
  # when this fiber has ≤2^14 points. Large fibers can be tested for
  # cancellation by independent conditions on two old coordinates.
  if len(G)>14:
   M['large fibers']+=1
   for W in same:
    for i,j in combinations(inds(W),2):
     v=[((u>>i&1)|((u>>j&1)<<1),z,w)for z,w in G for u in [z]]
     p=max(v,key=lambda q:q[0])
     if p[0]==3:E.append((x,p[2],p[1]));break
     y=next((q for q in v if q[0]==1),None);z=next((q for q in v if q[0]==2),None)
     if y and z:E.append((x,y[2]^z[2],y[1]^z[1]));break
    if E:break
   if E:break
   continue
  T=[(0,0)]
  for z,w in G:T +=[(z^a,w^b)for a,b in T]
  for y,w in T[1:]:
   if (x,w)in native:continue
   M['new dyads']+=1;new.append([x,w,y])
   if any((y&v).bit_count()>=2 for v in same):
    E.append((x,w,y));break
  if E:break
 Y=None
 if E:
  x,y,c=E[0];ww=next(w for w,v in B.items()if sum((c>>i)&1 for i in v)>=2)
  Y=[list(t)for t in F]
  for i in inds(c):Y[i][h]^=ww
  z=[0,0,0];z[a]=x;z[b]=y;z[h]=ww;Y.append(z);Y=[t for t in Y if all(t)]
  assert len(Y)<=152
  assert tensor(Y,6,6,6)=={(6*i+j,6*j+k):1<<(6*k+i)for i,j,k in product(range(6),repeat=3)}
 return M,len(U),new,Y

def main():
 P=argparse.ArgumentParser()
 P.add_argument('--seconds',type=int,default=10)
 P.add_argument('--schemes',nargs='+',type=int,default=[4])
 P.add_argument('--output',default='FMM-A2037-KW-paired-bank-hidden-dyads-result.json')
 Q=P.parse_args()
 A=load();R=[]
 for g in Q.schemes:
  p,F=A[g]
  for h,side in product(range(3),range(2)):
   a,b=(h+1+side)%3,(h+2-side)%3
   extra={t[a]for i,(_,X)in enumerate(A)if i!=g for t in X}
   S,N,New,Y=search(F,h,side,Q.seconds,extra)
   O=dict(seed=p,mode=h,side=side,n=N,stats=S,examples=New[:1000],found=bool(Y));R.append(O)
   print({k:v for k,v in O.items()if k!='examples'},flush=True)
   if Y:
    with Path(f'FMM-A2037-KW-hidden-dyad-verified-F2-r{len(Y)}.txt').open('x')as file:
     file.write('6 6 6 '+str(len(Y))+'\n')
     for z in Y:file.write(' '.join(map(str,z))+'\n')
    print('VERIFIED',len(Y),flush=True);break
 with Path(Q.output).open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
