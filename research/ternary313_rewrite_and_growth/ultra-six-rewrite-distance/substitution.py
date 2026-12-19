#!/usr/bin/env python3
"""Substitute coloop terms and project away their unknown remainders."""
from pencil_incidence import *
from seven import trial
from signed_exterior import signed
def proj(X,I):
 n=len(X[0]);Q=ker([X[j] for j in I],n);return [[sum(x*y for x,y in zip(row,q)) for q in Q] for row in X]
def primitive_tensor(F):
 # For testing over a small prime, clear one common denominator per mode.
 out=[]
 for X in F:
  d=math.lcm(*(Fraction(v).denominator for row in X for v in row));out.append([[int(d*v)for v in row]for row in X])
 return out
def one(T,I):
 F=[[[m[i][j] for j in compress([m[k]for k in I])[1]]for i in I]for m in T];ids=range(len(I))
 for a in range(3):
  A=F[a];n=rr(A);B=F[(a+1)%3];W=F[(a+2)%3];colo=[i for i in ids if rr([A[j]for j in ids if j!=i])<n]
  for l in range(1,len(colo)+1):
   for cut in C(colo,l):
    keep=[j for j in ids if j not in cut];K=list(range(len(keep)))
    for split in range(1<<l):
     bcut=[j for i,j in enumerate(cut)if split>>i&1];wcut=[j for i,j in enumerate(cut)if not(split>>i&1)]
     P1=proj(B,bcut);P2=proj(W,wcut)
     G=primitive_tensor([[X[j]for j in keep]for X in [A,P1,P2]])
     if any(not any(v)for X in G for v in X):continue
     Mb=[[bitset(v)for v in X]for X in G]
     z=trial(Mb,K)
     if z:return {"axis":a,"cut":cut,"bcut":bcut,"wcut":wcut,"type":"binary exterior","subproof":z}
     z=signed(G,K)
     if z:return {"axis":a,"cut":cut,"bcut":bcut,"wcut":wcut,"type":"signed exterior","subproof":z}
 return None
def main():
 d=json.loads(src.read_bytes());T=[d[k]for k in "uvw"]
 st=json.loads((D/"eight-signed-pencils.json").read_text())["unresolved"];g={};fail=[]
 for I in st:
  z=one(T,I)
  if z:g[str(I)]=z
  else:fail.append(I)
 print(json.dumps({"certificates":g,"unresolved":fail},indent=2))
if __name__=="__main__":main()
