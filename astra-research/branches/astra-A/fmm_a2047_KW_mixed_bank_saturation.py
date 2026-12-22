"""A2047: find new dyads in the actual mixed-bank paired span, retaining
precise dependency support and component-crossing provenance."""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import product,combinations
import argparse,json,time
from fmm_a2035_KW_mixed_bank_152 import load
from fmm_a2027_KW_nonuniform_sections import dyad,nullspace,components,tensor
from fmm_a1992_KW_rank153_F2_mod4_audit import inds

def basecols(D):
 Q={}
 for i,x in enumerate(D):
  n=1<<i
  while x:
   j=x.bit_length()-1
   if j not in Q:Q[j]=(x,n);break
   a,b=Q[j];x^=a;n^=b
 return Q

def bank(A,h,side=0):
 a,b=(h+1+side)%3,(h+2-side)%3;B={}
 for k,(_,F)in enumerate(A):
  for t in F:
   x,y=t[a],t[b];f,w=B.setdefault((x,y),(t.copy(),[0]*len(A)))
   w[k]^=t[h]
 T=[[t[j]if j!=h else w[0]for j in range(3)]for t,w in B.values()]
 D=[dyad(t[a],t[b])for t in T]
 L=nullspace(D);C=components(L,T)
 component={i:k for k,(I,J)in enumerate(C)for i in I}
 for i in range(len(T)):
  if i not in component:component[i]=len(C)+i
 return T,D,component

def search(A,h,side,tmax):
 a,b=(h+1+side)%3,(h+2-side)%3
 F,D,component=bank(A,h,side);N=len(F);Q=basecols(D)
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
 # The rank≤2 row-space plane combinations above are complete for pairs
 # of given directions. Add all 3-sums from low-support directions as a
 # distinct, explicit pilot only.
 for x,y,z in combinations([x for x in S if x.bit_count()<=2],3):
  u=x^y^z
  if u:U.add(u)
 M=Counter();new=[];native={(f[a],f[b])for f in F};E=[]
 t0=time.monotonic()
 for x in sorted(U,key=lambda x:(x.bit_count(),x)):
  if time.monotonic()-t0>tmax:break
  if not x:continue
  C=[0]*n
  for i in inds(x):C=[u^v for u,v in zip(C,P[i])]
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
  if len(G)>14:
   M['large fibers skipped']+=1;continue
  T=[(0,0)]
  for z,w in G:T +=[(z^a,w^b)for a,b in T]
  for y,w in T[1:]:
   if (x,w)in native:continue
   M['new dyads']+=1
   ct={component[i]for i in inds(y)};M[f'touches {len(ct)} components']+=1
   new.append([x,w,y,sorted(ct)])
   K=Counter(F[i][h]for i in inds(y));z=K.pop(0,0)
   if K:
    t,v=K.most_common(1)[0]
    if v>=z+2:
     E.append((x,w,y,t));break
  if E:break
 Y=None
 if E:
  x,y,c,w=E[0];Y=[list(t)for t in F]
  for i in inds(c):Y[i][h]^=w
  z=[0,0,0];z[a]=x;z[b]=y;z[h]=w;Y.append(z);Y=[t for t in Y if all(t)]
  assert len(Y)<=152
  assert tensor(Y,6,6,6)=={(6*i+j,6*j+k):1<<(6*k+i)for i,j,k in product(range(6),repeat=3)}
 return M,len(U),new,Y

def main():
 P=argparse.ArgumentParser()
 P.add_argument('--seconds',type=int,default=10)
 P.add_argument('--output',default='FMM-A2047-KW-mixed-bank-saturation-result.json')
 Q=P.parse_args()
 A=load();R=[]
 for h,side in product(range(3),range(2)):
  S,N,New,Y=search(A,h,side,Q.seconds)
  O=dict(mode=h,side=side,n=N,stats=S,examples=New,found=bool(Y));R.append(O)
  print({k:v for k,v in O.items()if k!='examples'},flush=True)
  if Y:
   with Path(f'FMM-A2047-KW-hidden-dyad-verified-F2-r{len(Y)}.txt').open('x')as file:
    file.write('6 6 6 '+str(len(Y))+'\n')
    for z in Y:file.write(' '.join(map(str,z))+'\n')
   print('VERIFIED',len(Y),flush=True);break
 with Path(Q.output).open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
