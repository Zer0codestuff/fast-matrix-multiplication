"""Rigorous singleton-peel test of actual physical dyad ranks on anchor cores."""
from collections import deque,Counter,defaultdict
from itertools import product
from array import array
from fractions import Fraction
from pathlib import Path
import json,sys
import verify_tensor as V

def pair(T,h,i,n):
 a,b=(h+1)%3+1,(h+2)%3+1
 return ((x*n+y,p*q)for (x,p),(y,q)in product(T[i][a],T[i][b]))

def run(path,prefix):
 d,T,R,l,sha=V.read(path);A=json.loads(Path(str(path).removesuffix('.txt.gz')+'-tags.json').read_text());tags=[(k,tuple(v),r)for k,v,r in A]
 N=(d[-1]-1)//2
 Q=(0,1,2,3,4,5,N-1,N);J=[i for i,(k,V0,r) in enumerate(tags) if all(j in Q for j in V0)]
 result=[]
 for h in range(3):
    a,b=(h+1)%3+1,(h+2)%3+1;w=d[b-1]*d[b%3];m=d[a-1]*d[a%3]*w
    K=array('H',[0])*m;X=array('H',[0])*m
    for i,x in enumerate(J,1):
       for j,v in pair(T,h,x,w):
          K[j]+=1;X[j]^=i
    D=deque(i for i,c in enumerate(K)if c==1);S=set(range(1,len(J)+1));piv=[]
    while D:
       j=D.popleft()
       if K[j]!=1:continue
       i=X[j];assert i in S;S.remove(i);piv.append((J[i-1],j))
       for k,v in pair(T,h,J[i-1],w):
          K[k]-=1;X[k]^=i
          if K[k]==1:D.append(k)
    P0=65521;M=defaultdict(list)
    for i in S:
       for j,v in pair(T,h,J[i-1],w):
          if v%P0:M[j].append((i,v%P0))
    C={}
    for j in sorted(M,key=lambda j:len(M[j])):
       R=dict(M[j])
       while R:
          k=min(R);a=R[k]
          if k not in C:
             b=pow(a,-1,P0);C[k]={i:v*b%P0 for i,v in R.items()};break
          for i,v in C[k].items():
             b=(R.get(i,0)-a*v)%P0
             if b:R[i]=b
             else:R.pop(i,None)
       if len(C)==len(S):break
    z=dict(axis=h,products=len(J),singleton_peeled=len(piv),remaining=len(S),rank_mod65521_remaining=len(C),total_certified_lower_rank=len(piv)+len(C),candidate_kernel_quotient_dim=len(S)-len(C))
    print(z,flush=True)
    result.append(dict(**z,pivots=piv,remainder_term_indices=[J[i-1]for i in sorted(S)]))
    Path(prefix+'_result.json').write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':run(Path(sys.argv[1]),sys.argv[2])
