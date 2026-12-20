from binary425_D415_lone_mixed_circuit_local_complete_search import bits,basis,allspan,ins,mat,aenc,benc,canon
from pathlib import Path
import json
J=json.load(open('binary425-D416-harvest-complete-local-core-3.json'))['survivors'];out=[];dependent=0
def pure(x,n):
 a=0;b=0
 for j in range(4):
  y=x>>(n*j)&((1<<n)-1)
  if y:
   assert not b or b==y;b=y;a|=1<<j
 return a,b

def rank1rays(X,n):
 D=set(X);return [ (a,b,mat(a,b,n))for a in range(1,16)for b in range(1,1<<n)if mat(a,b,n)in D]

def LA(a,p):return sum(p<<(2*j)for j in bits(a))
def LB(b,q):return (b if q&1 else 0)|((b<<5)if q&2 else 0)
def addbasis(R,c,A,O):
 for a,b,z in A:
  if not ins(R,z):continue
  for W in ([3,5,1][c],[3,5,1][c]^9):
   opts=[(LA(a,p),LB(b,q))for p in range(1,4)for q in range(1,4)if ((q if p&1 else 0)^((q<<2)if p&2 else 0))==W];assert len(opts)==1;O+=opts
for i, (ti,T,L,a,B,mix,H) in enumerate(J):
 M=[];b0,u0,v0=mix;M.append((aenc(a,u0),benc(v0,b0)))
 for b,u,v in H:M.append((aenc(a,u),benc(v,b)))
 if len(B)==2:addbasis({},0,[(a,B[0]^B[1],mat(a,B[0]^B[1]))],M)
 EL={};addbasis(EL,1,rank1rays(allspan(L),3),M);assert len(EL)==3
 CL=[(a^u,b^v,mat(a^u,b^v))for b,u,v in H];addbasis({},2,CL,M)
 O=basis(sum(b<<(10*j)for j in bits(a))for a,b in M)
 if len(O)!=len(M):dependent+=1;continue
 out.append(f'{i} {len(M)} {1+2*len(H)}\n'+'\n'.join(f'{a} {b}'for a,b in M)+'\n')
Path('binary425-D416-local-span-inputs.txt').write_text(''.join(out))
print('inputs',len(out),'dependent',dependent)
