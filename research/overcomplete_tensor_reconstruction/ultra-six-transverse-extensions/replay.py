#!/usr/bin/env python3
"""Replay separation examples, the explicit synthesis, and scaled families."""
from transverse import *
def cycle(k=1):
 zero=[[0]*5 for _ in range(5)]
 US=[[1,0],[0,1],[1,1]];VS=[[1,1],[2,1],[1,3]]
 A=[]
 for j in range(3):
  B=[r.copy()for r in zero]
  B[j][3:5]=US[j]
  for l in range(2):B[3+l][j]=VS[j][l]
  A.append(B)
 return [[[u*(q==r)for u in base for q in range(k)]for base in B for r in range(k)]for B in A]
def synth():
 H=[[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]];Hi=inv(H)
 eig=[[0,1,2,4],[1,3,7,8],[-1,0,2,5]]
 def diag(r):return [[x*(i==j)for j in range(len(r))]for i,x in enumerate(r)]
 ref=[mm(mm(H,diag(e)),Hi)for e in eig]
 A=[[r[:3]for r in B[:3]]for B in ref]
 z=analysis(A,1,True);assert z["status"]=="unique commuting extension"
 E=z.pop("extension");d=len(E[0]);Q0=I(d)
 atom=[];projectors=[]
 for j,t in enumerate(eig[0]):
  P=I(d)
  for l,s in enumerate(eig[0]):
   if j!=l:P=[[x/(t-s)for x in r]for r in mm(P,sub(E[0],diag([s]*d)))]
  assert rank(P)==1 and mm(P,P)==P
  for k in range(3):assert mm(E[k],P)==[[eig[k][j]*x for x in r]for r in P]
  projectors.append(P)
  p=[r[:3]for r in P[:3]]
  i,j0=next((i,j)for i,j in itertools.product(range(3),repeat=2)if p[i][j])
  u=[r[j0]for r in p];v=[x/p[i][j0] for x in p[i]];assert [[x*y for y in v]for x in u]==p
  atom.append({"u":u,"v":v})
 assert all(sum(B[i][j]for B in projectors)==Q0[i][j]for i,j in itertools.product(range(d),repeat=2))
 for k,B in enumerate([I(3)]+A):
  for i,j in itertools.product(range(3),repeat=2):
   assert sum(t["u"][i]*t["v"][j]*(1 if k==0 else eig[k-1][b])for b,t in enumerate(atom))==B[i][j]
 return {"status":z["status"],"eigenvalues":eig,"rank":4,"projective_dyads":atom,"equations_checked":36}
def last_packet():
 # Independent of the denied radius-nine write: isolate one pre-existing
 # 8-term 5×5×5 packet and compare the two different exact obstructions.
 from pathlib import Path
 here=Path(__file__).resolve().parent
 d=json.loads((here.parent/"ultra-six-rewrite-distance/last-packet-5x5x5.json").read_bytes())
 F=list(zip(*d["terms"]));A,B,W=F
 def mat(x):
  c=[sum(v*w for v,w in zip(a,x))for a in A]
  return [[sum(v*b[i]*w[j]for v,b,w in zip(c,B,W))for j in range(5)]for i in range(5)]
 q=[2,-3,-3,0,1];K=inv(mat(q));assert K
 vals=[[-1,-2,-3,-1,-2],[3,-2,0,3,-2],[1,-3,-1,1,-2],[-3,2,0,-2,3]]
 M=[mm(mat(z),K) for z in vals]
 # The algorithm demands all pairs be maximal rank for reconstruction.
 # Our earlier witness only demands the pairs adjacent to the fixed x.
 Z=[comm(M[0],x)for x in M[1:]]
 assert all(rank(W)==4 for W in Z)
 R=kernel(sum((kernel(W)for W in Z),[]),5)
 assert len(R)<2
 return {"support":d["source_slots_zero_based"],"target":7,"contraction_values":vals,"three_fixed_slice_right_kernel_span":5-len(R),"permitted_right_kernel_span":3}
def main():
 B=[[[0,0,0],[0,1,0],[0,0,-1]],[[-1,1,0],[-1,2,0],[0,1,-1]],[[-2,2,0],[-1,2,1],[0,0,0]]]
 B0=analysis(B,1);assert B0["status"]=="diagonal block obstruction"
 G={}
 for k in (1,2,3,5):
  N=analysis(cycle(k),k);assert N["status"]=="cycle obstruction";G[k]=N
 Z={"diagonal_block_example":{"normalized_slices":B,"replay":B0},"cycle_family":G,"constructive_fixture":synth()}
 print(json.dumps(Z,default=str,indent=2))
if __name__=="__main__":main()
