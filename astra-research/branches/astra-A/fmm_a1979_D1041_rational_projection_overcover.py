"""A necessary envelope bound for codimension-2 common physical projections.
Upper bound on slot deaths, not an actual surviving tape."""
from pathlib import Path
import collections as co,itertools as it,json
from flint import fmpq as Q,fmpq_mat as M
from fmm_a1978_D1041_8_to_6_coordinate_frontier import load
def rms(O):
 if not O:return ()
 A,n=M(O).rref();return tuple(tuple(A[i,j]for j in range(8))for i in range(n))
def key(T):return [[str(q)for q in row]for row in T]
def features(F,h):
 K={j:co.Counter()for j in (1,2,4)}
 for T in F:
  for axis,col in [[(0,False),(2,False)],[(0,True),(1,False)],[(1,True),(2,True)]][h]:
   x=T[axis];X=M([x[i:i+8]for i in range(0,64,8)])
   if not col:X=X.transpose()
   R=rms(X.tolist());K[len(R)][R]+=1
 return K
def main():
 F=load();R=[]
 for h in range(3):
  K=features(F,h)
  Z=[*K[1],*K[2]];L={rms(A+B)for A,B in it.combinations(Z,2)}
  L.update(Z);O=[]
  for H in L:
   b=[sum((2*int(len(H)+1>len(rms(H+J))) if j==1 else
        (len(H)+j-len(rms(H+J)))if j==2 else int(len(H)+j-len(rms(H+J))>=2))*cnt
        for J,cnt in K[j].items())for j in (1,2,4)]
   O.append([sum(b),b,key(H)])
  best=sorted(O,reverse=True)
  print(h,'unique envelopes',len(L),'max pair cover',best[0],flush=True)
  R.append(dict(axis=h,unique_L=len(L),best=best[:12]))
 with Path('FMM-A1979-rational-codim2-overcover-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
