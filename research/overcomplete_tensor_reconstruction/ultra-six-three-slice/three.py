#!/usr/bin/env python3
"""Exact three-slice commuting-extension reconstruction on explicit rank charts."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"ultra-six-transverse-extensions"))
from transverse import *
from pencil_examples import make,diag

def frame(A,B):
 n=len(A);G=comm(A,B);W=tr(rows(tr(G)));v=len(W[0])if W else 0
 if not v or v%2:return
 L0=left(W);V=mm(L0,G)
 assert mm(W,V)==G
 Q0=kernel(tr(W));Q1=tr(kernel(V));k=v//2
 P=mm(Q0,mm(A,W));Q=mm(Q0,mm(B,W))
 T=kernel(hcat(neg(Q),P))
 S=kernel(tr(mm(V,mm(A,Q1))+mm(V,mm(B,Q1))))
 return k,W,V,T,S

def models(A,B):
 f=frame(A,B)
 if not f:return
 k,W,V,T,S=f;d=2*k
 if len(T)!=len(S):return
 X=tr([r[:d]for r in T]);Y=tr([r[d:]for r in T])
 U=[r[:d]for r in S];Z=[r[d:]for r in S]
 return f,[mm(U,Y),mm(Z,X),sub(mm(U,X),mm(Z,Y))]

def complete(A,B,W,V,T):
 d=len(W[0]);k=d//2;n=len(A)
 if len(T)!=k:return {"status":"ambiguous subspace"}
 L=mm(W,tr([r[:d]for r in T]));M=mm(W,tr([r[d:]for r in T]))
 U=hcat(M,neg(L))
 if rank(U)!=d:return {"status":"extension has deficient left pair"}
 Z=mm(left(U),mm(W,V));R=Z[:k];S=Z[k:]
 assert mm(U,Z)==comm(A,B)
 G=hcat(L,neg(M));rhs=sub(mm(B,L),mm(A,M));u0=mm(left(G),rhs)
 if mm(G,u0)!=rhs:return {"status":"top-right obstruction"}
 A0=hcat(A,L)+hcat(R,u0[k:]);B0=hcat(B,M)+hcat(S,u0[:k])
 if nz(comm(A0,B0)):return {"status":"noncommuting completed pair"}
 return {"status":"commuting extension","size":n+k,"extension":[A0,B0]}

def direct(A,B):
 f=frame(A,B)
 if not f:return {"status":"pair rank out of scope"}
 k,W,V,T,S=f
 return complete(A,B,W,V,T)

def joint(A,B,depth=0):
 f=models(A,B)
 if not f:return {"status":"pair dimensions out of scope"}
 (k,W,V,T,S),G=f
 s=len(T)-k
 if s==0:return complete(A,B,W,V,T)
 if s<0 or s>=k:return {"status":"outside second recovery chart","k":k,"s":s}
 Q=I(len(T));ms=[G[0],G[1],G[2]]
 for j in range(1,depth+1):
  ms.append(add(G[0],[[j*a for a in r]for r in G[1]]))
  ms.append(add(G[1],[[j*a for a in r]for r in G[2]]))
  ms.append(add(G[2],[[j*a for a in r]for r in G[0]]))
 rs=[rank(g)for g in ms]
 if any(z>2*s for z in rs):return {"status":"paired quotient bilinear rank obstruction","k":k,"s":s,"ranks":rs}
 for g,z in zip(ms,rs):
  if z==2*s:Q=inter(Q,rows(g),len(T))
 if len(Q)!=s:return {"status":"insufficient intersection","k":k,"s":s,"intersection":len(Q),"ranks":rs}
 H=mm(kernel(Q),T);r=complete(A,B,W,V,H);r.update({"k":k,"s":s,"intersection":len(Q),"checked_bilinear_ranks":rs})
 return r
