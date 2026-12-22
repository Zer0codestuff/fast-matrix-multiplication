"""A2050: exact low-distortion gauge charts that leave the prior six-tape union."""
from pathlib import Path
from itertools import product
from collections import defaultdict,Counter
import argparse,json,subprocess,time
from fmm_a2035_KW_mixed_bank_152 import load
from fmm_a2027_KW_nonuniform_sections import dyad,nullspace,components,tensor
from fmm_a2036_KW_mixed_bank_lazy_circuits import analyze
from fmm_a2028_KW_optimal_free_bank import solve
from fmm_a1992_KW_rank153_F2_mod4_audit import inds

def left(w,a,b):
 q=0
 for i in inds(a):q^=(w>>(6*i))&63
 for i in inds(b):w^=q<<(6*i)
 return w
def right(w,a,b):
 q=0
 for i in range(6):
  if ((w>>(6*i)&63)&b).bit_count()%2:q^=a<<(6*i)
 return w^q
def chart(F,s,a,b):
 T=[]
 for t in F:
  z=t.copy();z[s]=left(z[s],a,b);h=(s-1)%3;z[h]=right(z[h],a,b);T.append(z)
 return T
def scan(F,H):
 R=[[]for _ in range(3)]
 for s in range(3):
  for a in range(1,64):
   for b in range(1,64):
    if (a&b).bit_count()%2:continue
    V=chart(F,s,a,b)
    for h in range(3):
     i,j=(h+1)%3,(h+2)%3
     Z={(t[i],t[j])for t in V}
     new=len(Z-H[h])
     if 0<new<=38:R[h].append((new,s,a,b))
 return [sorted(Z)for Z in R]

def build(A,h):
 a,b=(h+1)%3,(h+2)%3;H={}
 for k,F in enumerate(A):
  for t in F:
   z=(t[a],t[b])
   if z not in H:
    q=t.copy();q[h]=0;H[z]=q
   if k==0:H[z][h]^=t[h]
 S=list(H.values());D=[dyad(t[a],t[b])for t in S];L=nullspace(D);C=components(L,S)
 return S,C

def run(S,C,h,ms):
 for I,L in sorted(C,key=lambda q:len(q[1])):
  n=len(I);d=len(L);base=sum(not S[i][h]for i in I)
  if base==n:continue
  opt=solve(I,L,S,h,limit=25000)
  if opt is not None:
   if opt['removed']>base:return [2,n,d,0]
   continue
  if d>=32:return [1,n,d,0]
  P={i:sum((l>>i&1)<<j for j,l in enumerate(L))for i in I}
  H=Counter((P[i],S[i][h])for i in I)
  raw=(len(H),base+1,3500000,ms,*(v for (k,y),w in H.items()for v in (k,y,w)))
  p=subprocess.run(['./fmm_a2044_KW_weighted_rank_defect'],input=' '.join(map(str,raw))+'\n',text=True,capture_output=True,check=True)
  head,*ans=p.stdout.splitlines();info=list(map(int,head.split()))
  if info[0]==0:continue
  if info[0]==1:return [1,n,d,info[1]]
  D,fail=analyze([tuple(map(int,x.split()))for x in ans],list(range(len(ans))));assert not fail
  for i in I:
   x=P[i];y=S[i][h]
   for j in sorted(D,reverse=True):
    if x>>j&1:a0,b0,_=D[j];x^=a0;y^=b0
   S[i][h]=y
  return [2,n,d,info[1]]
 return [0,0,0,0]

def main():
 P=argparse.ArgumentParser()
 P.add_argument('--seed',type=int,default=4)
 P.add_argument('--limit',type=int,default=25)
 P.add_argument('--seconds',type=int,default=90)
 P.add_argument('--output',default='FMM-A2050-KW-gauge-bridges-result.json')
 Q=P.parse_args();A=load();F=A[Q.seed][1]
 ref={ (6*i+j,6*j+k):1<<(6*k+i) for i,j,k in product(range(6),repeat=3)}
 H=[{(t[(h+1)%3],t[(h+2)%3])for p,V in A for t in V}for h in range(3)]
 R=scan(F,H);start=time.monotonic();Z=[]
 print('scan count',[len(x)for x in R],'best',[x[:4]for x in R],flush=True)
 J=[]
 for h in range(3):
  for new,s,a,b in R[h][:36]:
   T=chart(F,s,a,b);assert tensor(T,6,6,6)==ref
   for kinds in (0,1):
    S,C=build(([F,T]if kinds==0 else [t for _,t in A]+[T]),h)
    non=max((len(K)for I,K in C),default=0)
    if non<32:
     touched=[(len(I),len(K))for I,K in C]
     J.append((len(S),non,new,h,s,a,b,kinds,S,C,touched))
 J.sort(key=lambda t:(t[7],t[1],t[2],t[0],t[3],t[4],t[5],t[6]))
 # Sample both two-bank and pooled cases, keyed by their actual dyad
 # supports in case two gauges have identical catalogs.
 # Gauge charts do not claim new rank unless the mixed support beats 153.
 m={}
 for t in J:
  q=t[3];i,j=(q+1)%3,(q+2)%3
  k=(t[7],q,tuple(sorted((v[i],v[j])for v in t[8])))
  m.setdefault(k,t)
 see=sorted(list(m.values()),key=lambda t:(t[1]>=22,t[2],t[7],t[1],t[0]))
 for n,ne,new,h,s,a,b,kinds,S,C,touched in see:
  if len(Z)>=Q.limit or time.monotonic()-start>=Q.seconds:break
  q=run(S,C,h,max(1000,int(1000*min(8,Q.seconds-(time.monotonic()-start)))))
  R0=dict(mode=h,chart=[s,a,b],library=bool(kinds),n=n,novel=new,components=touched,proof=q)
  Z.append(R0);print(R0,flush=True)
  if q[0]==2:
   U=[t for t in S if all(t)];r=len(U)
   assert r<=152 and tensor(U,6,6,6)==ref
   with Path(f'FMM-A2050-KW-gauge-bridges-r{r}-verified-F2.txt').open('x')as file:
    file.write(f'6 6 6 {r}\n')
    for t in U:file.write(' '.join(map(str,t))+'\n')
   print('VERIFIED',r,flush=True);break
 with Path(Q.output).open('x')as file:json.dump(dict(source=A[Q.seed][0],scanned=[len(x)for x in R],tests=Z),file,indent=2)
if __name__=='__main__':main()
