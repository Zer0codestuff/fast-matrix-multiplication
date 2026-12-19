#!/usr/bin/env python3
"""Necessary common-image tests for two-dimensional commuting extensions."""
from signed_exterior import *
def inv(X):
 n=len(X);M=[[(v%P)for v in row]+[int(i==j)for j in range(n)]for i,row in enumerate(X)]
 for i in range(n):
  t=next((k for k in range(i,n)if M[k][i]),None)
  if t is None:return
  M[t],M[i]=M[i],M[t];v=pow(M[i][i],-1,P);M[i]=[x*v%P for x in M[i]]
  for k in range(n):
   if k==i:continue
   v=M[k][i];M[k]=[(x-v*y)%P for x,y in zip(M[k],M[i])]
 return [r[n:]for r in M]
def mul(X,Y):return [[sum(x*y for x,y in zip(r,c))%P for c in zip(*Y)]for r in X]
def comm(X,Y):
 A=mul(X,Y);B=mul(Y,X);return [[(x-y)%P for x,y in zip(r,s)]for r,s in zip(A,B)]
def kern(X):
 X=[list(r)for r in X];n=len(X[0]);p=[];i=0
 for j in range(n):
  k=next((k for k in range(i,len(X))if X[k][j]),None)
  if k is None:continue
  X[i],X[k]=X[k],X[i];v=pow(X[i][j],-1,P);X[i]=[w*v%P for w in X[i]]
  for k in range(len(X)):
   if k!=i:
    w=X[k][j];X[k]=[(a-w*b)%P for a,b in zip(X[k],X[i])]
  p.append(j);i+=1
 return [[(1 if j==l else -X[p.index(j)][l]%P if j in p else 0)for j in range(n)]for l in range(n)if l not in p]
def calc(F,a):
 A=F[a];B=F[(a+1)%3];W=F[(a+2)%3]
 def mat(q):
  c=[sum(x*y for x,y in zip(q,t))for t in A]
  return [[sum(v*b[i]*w[j]for v,b,w in zip(c,B,W))%P for j in range(5)]for i in range(5)]
 rng=random.Random(631337); coord=lambda:[rng.randrange(-3,4)for _ in range(5)]
 for tc in range(6):
  z=coord();K=inv(mat(z))
  if not K:continue
  for _ in range(20):
   x=coord();X=mul(mat(x),K);choices=[];normals=[[],[]]
   for _ in range(15):
    y=coord();Y=mul(mat(y),K);C=comm(X,Y);m=[kern(C),kern(list(zip(*C)))]
    if not m[0]:return {"axis":a,"z":z,"x":x,"y":y,"rank":5}
    if len(m[0])!=1:continue
    choices.append(y)
    for i,ls in enumerate(m):
     normals[i]+=ls
     if prank(normals[i])>=4:return {"axis":a,"z":z,"x":x,"ys":choices,"side":i,"normals":normals[i],"normal_rank":prank(normals[i])}
 return None
def main():
 d=json.loads(src.read_bytes());T=[d[k]for k in "uvw"];I=(21,238,247,253,260,261,269,274)
 J=[compress([m[i]for i in I])[1]for m in T];F=[[[T[a][i][j]for j in J[a]]for i in I]for a in range(3)]
 print(json.dumps({"support":I,"witness":next((v for a in range(3)if (v:=calc(F,a))),None)},indent=2))
if __name__=="__main__":main()
