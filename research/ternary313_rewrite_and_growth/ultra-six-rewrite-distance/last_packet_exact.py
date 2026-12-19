#!/usr/bin/env python3
"""Independent all-integer adjugate certificate for the final 5 x 5 x 5 tensor."""
import hashlib,itertools,json,math
from pathlib import Path
D=Path(__file__).resolve().parent
def det(M):
 n=len(M)
 if not n:return 1
 if n==1:return M[0][0]
 return sum(((-1)**j)*v*det([row[:j]+row[j+1:] for row in M[1:]])for j,v in enumerate(M[0])if v)
def adj(M):
 n=len(M)
 return [[(-1)**(i+j)*det([row[:i]+row[i+1:]for k,row in enumerate(M)if k!=j])for j in range(n)]for i in range(n)]
def mm(X,Y):return [[sum(a*b for a,b in zip(row,col))for col in zip(*Y)]for row in X]
def primitive(v):
 h=math.gcd(*v);assert h
 if next(x for x in v if x)<0:h=-h
 return [x//h for x in v]
def main():
 raw=(D.parent/"astra-A/FMM-A255-native313-fixed-W-tangent-ternary-EXACT.json").read_bytes()
 assert hashlib.sha256(raw).hexdigest()=="3d628b407fbbae4dc43d768b86972fe7025342fc3dbd6e45d110894dcaff4eef"
 T=json.loads(raw);I=[21,238,247,253,260,261,269,274]
 axes=[("v",[3,4,12,22,13]),("w",[7,25,31,24,0]),("u",[0,23,1,2,21])]
 A,B,C=[[[T[k][i][j]for j in J]for i in I]for k,J in axes]
 def mat(q):
  c=[sum(x*y for x,y in zip(a,q))for a in A]
  return [[sum(v*b[i]*w[j]for v,b,w in zip(c,B,C))for j in range(5)]for i in range(5)]
 z=[2,-3,-3,0,1];x=[-1,-2,-3,-1,-2];ys=[[3,-2,0,3,-2],[1,-3,-1,1,-2],[-3,2,0,-2,3],[2,2,-3,1,-3]]
 Z=mat(z);h=det(Z);assert h
 K=adj(Z);assert mm(Z,K)==[[h*int(i==j)for j in range(5)]for i in range(5)]
 X=mm(mat(x),K);norm=[];indices=[]
 for y in ys:
  Y=mm(mat(y),K);XY=mm(X,Y);YX=mm(Y,X);M=[[a-b for a,b in zip(r,s)]for r,s in zip(XY,YX)]
  assert det(M)==0
  W=adj(M);idx=next(j for j in range(5)if any(row[j]for row in W));v=primitive([r[idx]for r in W]);assert all(sum(a*b for a,b in zip(row,v))==0 for row in M)
  indices.append(idx);norm.append(v)
 J=next(j for j in itertools.combinations(range(5),4)if det([[r[i]for i in j]for r in norm]));dl=det([[r[i]for i in J]for r in norm]);assert dl
 print(json.dumps({"support":I,"axes":axes,"reference_determinant":h,"commutator_ranks":[4]*4,"adjugate_columns":indices,"primitive_right_kernels":norm,"independent_coordinates":J,"kernel_minor":dl,"conclusion":"rank at least eight in characteristic zero"},indent=2))
if __name__=="__main__":main()
