#!/usr/bin/env python3
"""Support and common-incidence bounds for a one-dyad extension."""
from strassen_witness import *
from signed_exterior import compress
def rowbasis(L):
 p={}
 for x in L:
  x=list(map(Fraction,x))
  for j,u in sorted(p.items()):
   v=x[j]
   if v:x=[a-v*b for a,b in zip(x,u)]
  if any(x):
   j=next(i for i,v in enumerate(x)if v);h=x[j];x=tuple(t/h for t in x)
   for k,v in list(p.items()):
    f=v[j]
    if f:p[k]=tuple(a-f*b for a,b in zip(v,x))
   p[j]=x
 return tuple(p[j]for j in sorted(p))
def fragments(T,I,a):
 A,B,W=[compress([T[k][i]for i in I])[1]for k in [(a+t)%3 for t in range(3)]]
 A,B,W=[[[T[(a+t)%3][i][j]for j in J]for i in I]for t,J in enumerate((A,B,W))]
 n=len(A[0]);b=len(B[0]);c=len(W[0]);rec=[]
 for mask in range(1,1<<len(I)):
  J=list(members(mask));L=ker([A[i]for i in range(len(I))if i not in J],n)
  if not L:continue
  # The exact-support stratum is empty if any of its coordinates is
  # identically zero on L over the infinite field.
  if any(all(sum(x*y for x,y in zip(A[i],v))==0 for v in L)for i in J):continue
  B0=[B[i]for i in J];W0=[W[i]for i in J]
  rb=rr(B0);rc=rr(W0);lb=rb+rc-len(J)
  if lb>2:continue
  if len(L)==1:
   coef=[sum(x*y for x,y in zip(A[i],L[0]))for i in J]
   mat=[[sum(coef[z]*B[i][k]*W[i][l]for z,i in enumerate(J)) for l in range(c)]for k in range(b)]
   lb=rr(mat)
   if lb>2:continue
   B0=list(zip(*mat));W0=mat
  rec.append((mask,rowbasis(L),lb,rowbasis(ker(B0,b)),rowbasis(ker(W0,c))))
 return n,b,c,rec
def common(T,I,a):
 n,b,c,R=fragments(T,I,a)
 if n!=len(I)-2:return None
 U1=rowbasis(v for mask,L,lb,B,W in R if lb<=1 for v in L)
 whole=rowbasis(v for mask,L,lb,B,W in R for v in L)
 if len(whole)<n:return {"axis":a,"slicedim":n,"rank_at_most_two_span_bound":len(whole)}
 # Rank-one slices may always be included. If U fits in a rank-one
 # span of dimension n+1, the differences of all remaining atoms with
 # one fixed outside atom share a nonzero column ray and a row ray.
 P0=[(mask,L,B,W)for mask,L,lb,B,W in R if lb==2]
 tries=0
 def search(i,S,Cb,Cw):
  nonlocal tries
  if len(S)==n:return True
  for j in range(i,len(P0)):
   mask,L,B,W=P0[j];Y=rowbasis(S+L)
   if len(Y)==len(S):continue
   Z=rowbasis(Cb+B)
   if len(Z)==b:continue
   V=rowbasis(Cw+W)
   if len(V)==c:continue
   tries+=1
   if search(j+1,Y,Z,V):return True
  return False
 if not search(0,U1,(),()):return {"axis":a,"slicedim":n,"rank_at_most_one_span_bound":len(U1),"rank_two_supports":len(P0),"compatible_extensions":tries}
 return None
def main():
 d=json.loads(src.read_bytes());T=[d[k]for k in "uvw"];ls=json.loads((D/"eight-signed-short.json").read_text())["unresolved"];f=[];ok={}
 for I in ls:
  v=next((v for a in range(3) if (v:=common(T,I,a))),None)
  if v:ok[str(I)]=v
  else:f.append(I)
 print(json.dumps({"certificates":ok,"unresolved":f},indent=2))
if __name__=="__main__":main()
