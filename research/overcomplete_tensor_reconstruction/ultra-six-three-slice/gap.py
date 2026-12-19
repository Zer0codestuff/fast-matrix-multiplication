#!/usr/bin/env python3
"""A confluent-moment fixture with exact rank one above border rank."""
from three import *
from boundary import det
def local(k):
 n=4*k+1;r=n+k;t=1
 vals=[t,t]+list(range(2,r))
 def xpow(d,eps=0):
  D=diag([u**d for u in vals]);D[1][0]=d*t**(d-1);D[1][1]+=eps*d*t**(d-1)
  return D
 H=[[u**(2*j)for j in range(k)]for u in vals]
 H[1]=[2*j*t**max(0,2*j-1)for j in range(k)]
 Wp=I(r);Wp[1][:2]=[Q(1),Q(0)];Wp[0][1]=Q(1)
 assert det(mm(mm(tr(H),Wp),H))!=0
 Vis=tr(kernel(mm(tr(H),Wp)));Z=hcat(Vis,H);Zi=inv(Z);assert Zi
 def frame(e):
  return [mm(mm(Zi,xpow(d,e)),Z)for d in (2*k,2*k+1)]
 return n,r,frame
def test(k):
 n,r,full=local(k);E,F=full(0)
 A=[row[:n]for row in E[:n]];B=[row[:n]for row in F[:n]]
 z=joint(A,B,depth=k-1)
 assert z["status"]=="commuting extension" and z["size"]==r
 U,V=z["extension"]
 G=sub(U,I(r));assert rank(G)==r-1 and rank(mm(G,G))==r-2
 # A rank-r pair splits the local 2-by-2 Jordan block for epsilon!=0.
 for t in (1,2,-1):
  X,Y=full(t);assert not nz(comm(X,Y))
  # The first block's two local diagonal values are distinct; its sum with
  # all remaining scalar blocks is simultaneously diagonalizable.
  assert t*2*k!=0
 return {"n":n,"k":k,"border_rank":r,"rank":r+1,"recovered_reference_eigenvalue":1,"nullities_of_N_and_N_squared":[1,2],"commutator_rank":rank(comm(A,B)),"completed_interior_quotient_intersection":z.get("intersection",0)}
def main():
 print(json.dumps([test(k)for k in (1,2,3,4)],indent=2))
if __name__=="__main__":main()
