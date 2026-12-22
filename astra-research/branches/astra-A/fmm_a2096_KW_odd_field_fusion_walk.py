"""A2096: physical F3 replay of candidates from the three local fusions."""
from pathlib import Path
from itertools import product
from collections import defaultdict
import argparse,subprocess,json
from flint import nmod_mat as NM
from fmm_a2039_KW_rational_conic_reduction import load
from fractions import Fraction

def sparse_sum(T,p=3):
 R=defaultdict(int)
 for t in T:
  for (i,u),(j,v),(k,w)in product(*(z.items()for z in t)):
   R[i,j,k]=(R[i,j,k]+u*v*w)%p
 return {k:x for k,x in R.items()if x}

def source_coordinate(T,h,p=3):
 S=NM([[int(t[h].get(i,0))%p for i in range(36)]for t in T],p)
 X,r=S.rref();J=[];F=[]
 for i in range(r):
  v=list(map(int,X.entries()[36*i:36*(i+1)]))
  J.append(next(j for j,x in enumerate(v)if x));F.append(v)
 return J,F

def main():
 P=argparse.ArgumentParser()
 P.add_argument('--seconds',type=int,default=80)
 P.add_argument('--seed',type=int,default=2096)
 P.add_argument('--output',default='FMM-A2096-KW-odd-field-fusion-result.json')
 Q=P.parse_args();p,F=next(load());F=[[{i:int(x)%3 for i,x in v.items()if int(x)%3}for v in t]for t in F]
 A=json.load(open('FMM-A2055-KW-nonuniform-pair-fusion-rank-result.json'))
 U=[o for o in A['results']if not o['proof']]
 V=[];p0=Path('FMM-A2096-KW-local-f3-input.txt')
 with p0.open('x')as file:
  file.write(str(len(U))+'\n')
  for o in U:
   I=o['products'];T=[F[i]for i in I];S=[source_coordinate(T,h)for h in range(3)]
   file.write(' '.join(map(str,(len(I),*(len(j)for j,v in S))))+'\n')
   for t in T:
    W=[sum((t[h].get(i,0)==k)<<j for j,i in enumerate(S[h][0]))for h in range(3)for k in (1,2)]
    file.write(' '.join(map(str,W))+'\n')
   V.append((I,S))
 P0=subprocess.run(['./fmm_a2096_KW_odd_field_fusion_walk',str(p0),str(Q.seconds),'2',str(Q.seed)],capture_output=True,check=True,text=True)
 W=P0.stdout.splitlines();print(P0.stdout,flush=True)
 O=dict(source=p,rows=W)
 if W[0].startswith('CANDIDATE '):
  _,j,r=W[0].split();j,r=int(j),int(r);I,S=V[j];Y=[]
  for t in W[1:]:
   U=list(map(int,t.split()));T=[]
   for h,(J,Fh)in enumerate(S):
    x,y=U[2*h:2*h+2];q=[0]*36
    for i,v in enumerate(Fh):
     s=(x>>i&1)+2*(y>>i&1)
     if s:q=[(f+s*w)%3 for f,w in zip(q,v)]
    T.append({i:x for i,x in enumerate(q)if x})
   if all(T):Y.append(T)
  assert len(Y)==r and sparse_sum(Y)==sparse_sum([F[i]for i in I])
  V=[t for i,t in enumerate(F)if i not in set(I)]+Y
  assert len(V)<=152 and sparse_sum(V)=={(6*i+j,6*j+k,6*k+i):1 for i,j,k in product(range(6),repeat=3)}
  X=Path(f'FMM-A2096-KW-odd-field-r{len(V)}-verified-F3.json')
  with X.open('x')as file:json.dump(dict(n=[6,6,6],m=len(V),**{c:[[t[h].get(i,0)for i in range(36)]for t in V]for h,c in enumerate('uvw')}),file,indent=2)
  print('VERIFIED',X,flush=True);O['verified']=X.name
 with Path(Q.output).open('x')as file:json.dump(O,file,indent=2)
if __name__=='__main__':main()
