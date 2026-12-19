#!/usr/bin/env python3
from substitution import *
from strassen_witness import maps
Std=[
 [[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]],
 [[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]],
 [[1,0,0,1],[0,0,1,-1],[0,1,0,1],[1,0,1,0],[-1,1,0,0],[0,0,0,1],[1,0,0,0]]]
targetbad=[set(t for t in C(range(7),3)if rr([A[j]for j in t])<3)for A in Std]
def strassen(F):
 if any(rr(X)<4 for X in F):return None
 deps=[ker(zip(*X),7)for X in F];small=[set(t for t in C(range(7),3)if rr([A[j]for j in t])<3)for A in F]
 for h in itertools.permutations(range(7)):
  if any(any(tuple(sorted(h[j] for j in t)) not in targetbad[a]for t in small[a])for a in range(3)):continue
  scal=[maps(deps[a],Std[a],h)for a in range(3)]
  for i,j in C(range(3),2):
   if scal[i] is None or scal[j] is None:continue
   k=3-i-j;z=[1/Fraction(x*y)for x,y in zip(scal[i],scal[j])]
   if any(sum(r[p]*z[p]*Std[k][h[p]][t]for p in range(7))for r in deps[k]for t in range(4)):continue
   sc=scal.copy();sc[k]=z;return {"target_slots":h,"scales":[[str(v)for v in z]for z in sc]}
 return None
def check(T,I):
 F=[[[m[i][j] for j in compress([m[k]for k in I])[1]]for i in I]for m in T];ids=range(len(I))
 for a in range(3):
  A=F[a];n=rr(A);B=F[(a+1)%3];W=F[(a+2)%3];colo=[i for i in ids if rr([A[j]for j in ids if j!=i])<n]
  for i in colo:
   keep=[j for j in ids if j!=i]
   for bq in (True,False):
    X=proj(B,[i]) if bq else B;Y=W if bq else proj(W,[i]);G=[[X[j]for j in keep]for X in (A,X,Y)]
    v=strassen(G)
    if v:return {"axis":a,"cut":i,"opposite_projection":"B"if bq else"W","strassen":v}
 return None
def main():
 d=json.loads(src.read_bytes());T=[d[k]for k in "uvw"];Z=json.loads((D/"eight-signed-substitution.json").read_text())["unresolved"];g={};f=[]
 for I in Z:
  v=check(T,I)
  if v:g[str(I)]=v
  else:f.append(I)
 print(json.dumps({"certificates":g,"unresolved":f},indent=2))
if __name__=="__main__":main()
