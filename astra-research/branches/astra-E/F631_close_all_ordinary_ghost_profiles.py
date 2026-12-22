#!/usr/bin/env python3
from pathlib import Path
from itertools import product,combinations,permutations
from fractions import Fraction as Q
import json
from collections import Counter
from F616_fractional_projection_cut_saturated import coords,marker
P=Path(__file__).parent
def shape(s):return (s>>8,s>>4&15,s&15)
def add(a,b):
 d=dict(a)
 for i,c in b.items():
    d[i]=d.get(i,0)+c
    if not d[i]:del d[i]
 return d
def scale(a,b):return {i:x*b for i,x in a.items()}if b else {}
def mul(a,b):
 d={}
 for i,c in a.items():
    for k,j in b.items():
       e=tuple(x+y for x,y in zip(i,k));d[e]=d.get(e,0)+c*j
 return {i:x for i,x in d.items() if x}
def sub(a,b):return add(a,scale(b,-1))
def mono(v,n):
 s=[0]*n
 if v>=0:s[v]=1
 return {tuple(s):1}
def determinant(M,n):
 A={};d=len(M)
 for p in permutations(range(d)):
    v=mono(-1,n)
    for i,j in enumerate(p):
       v=mul(v,M[i][j])
       if not v:break
    e=sum(p[i]>p[j]for i in range(d)for j in range(i+1,d))
    A=add(A,scale(v,(-1)**e))
 return A
def adj(M,n):
 r=len(M)
 return [[scale(determinant([[M[k][l]for l in range(r)if l!=i]for k in range(r)if k!=j],n),(-1)**(i+j))for j in range(r)]for i in range(r)]
def matrixmul(A,B):
 C=[[{}for j in B[0]]for i in A]
 for i,row in enumerate(A):
  for k,a in enumerate(row):
   if a:
    for j,b in enumerate(B[k]):
      if b:C[i][j]=add(C[i][j],mul(a,b))
 return C
def combine(T,s):
 M=[[{}for j in T[0][0]]for i in T[0]]
 for w,N in zip(s,T):
    if w:M=[[add(a,scale(b,w))for a,b in zip(x,y)]for x,y in zip(M,N)]
 return M
def independent(vars,target):
 E={};D={}
 for i,y0 in enumerate(vars):
    y=y0;w={i:Q(1)}
    for k in sorted(E):
       if y.get(k):q=Q(y[k])/E[k][k];y=sub(y,scale(E[k],q));w=sub(w,scale(D[k],q))
    if y:k=min(y);E[k]=y;D[k]=w
 x=target;g={}
 for k in sorted(E):
    if x.get(k):q=Q(x[k])/E[k][k];x=sub(x,scale(E[k],q));g=add(g,scale(D[k],q))
 return g if not x else None
def prove5(S,G,u0):
 if len(S)!=5:return None
 n=len(G)
 for a in range(3):
    C=sorted({x[a]for x in [*S,*G]})
    if len(C)!=4:continue
    q=sorted(set(range(3))-{a});X,Y=[sorted({x[j]for x in [*S,*G]})for j in q]
    M=[[{}for y in Y]for x in X]
    for v in S:
       i=X.index(v[q[0]]);j=Y.index(v[q[1]]);M[i][j]=mono(n+C.index(v[a]),n+4)
    for j,v in enumerate(G):
       i=X.index(v[q[0]]);k=Y.index(v[q[1]]);M[i][k]=add(M[i][k],mul(mono(j,n+4),mono(n+C.index(v[a]),n+4)))
    mino=[]
    for ij,kl in product(combinations(range(len(X)),2),combinations(range(len(Y)),2)):
        i,j=ij;k,l=kl
        d=sub(mul(M[i][k],M[j][l]),mul(M[i][l],M[j][k]))
        if d:mino.append(((i,j,k,l),d))
    C0=[(idx,z,mul(v,mono(z,n+4)))for idx,(ij,v)in enumerate(mino)for z in range(-1,n)]
    for i in range(4):
       S2=mul(mono(n+i,n+4),mono(n+i,n+4))
       R=independent([x[2]for x in C0],S2)
       if R is not None:
          return dict(mode=a,slice_coordinate=C[i],cross_coeffs=[(mino[C0[j][0]][0],C0[j][1],str(x))for j,x in sorted(R.items())])
 return None
def block(M,i,j):return [[M[x][y]for y in j]for x in i]
def isone(A):return bool(A) and all(not any(a) for a in A)
def prove6_oriented(S,G,p0,trans):
 if len(S)!=6:return None
 n=len(G)
 for a in range(3):
    C=[j for j in range(4) if p0[a]>>j&1]
    if len(C)!=3:continue
    b,c=sorted(set(range(3))-{a});assert p0[b]==p0[c]==15
    if trans:b,c=c,b
    M=[[[{}for j in range(4)]for i in range(4)]for k in C]
    for x in S:M[C.index(x[a])][x[c]][x[b]]=mono(-1,n)
    for h,x in enumerate(G):
       z=M[C.index(x[a])];z[x[c]][x[b]]=add(z[x[c]][x[b]],mono(h,n))
    for U,V in product(combinations(range(4),2),repeat=2):
      UC=sorted(set(range(4))-set(U));VC=sorted(set(range(4))-set(V))
      if any(any(row)for X in M for row in block(X,UC,V)):continue
      # Search for a fixed invertible normalizer with determinant that is an
      # explicitly nonzero constant for all free ghost parameters.
      for q in product((0,1,-1),repeat=3):
       if not any(q):continue
       L=combine(M,q);dt=determinant(L,n)
       if not isone(dt):continue
       J=adj(L,n)
       T=[matrixmul(A,J)for A in M]
       if any(any(row) for A in T for row in block(A,UC,U)):continue
       if any(A[U[0]][U[1]] or A[U[1]][U[0]] or A[U[0]][U[0]]!=A[U[1]][U[1]]for A in T):continue
       ok=True;found=None
       for i,j in combinations(range(3),2):
         BC=matrixmul(T[i],T[j]);CB=matrixmul(T[j],T[i])
         D=[[sub(a,b) for a,b in zip(x,y)] for x,y in zip(BC,CB)]
         if any(any(row)for row in block(D,UC,UC)):ok=False;break
         if isone(determinant(block(D,U,UC),n)):found=(i,j)
       if ok and found:return dict(mode=a,transposed=trans,V=V,U=U,normal=q,pair=found,constant_det=list(dt.values())[0])
 return None
def prove6(S,G,p0):return prove6_oriented(S,G,p0,False) or prove6_oriented(S,G,p0,True)
if __name__=='__main__':
 T=json.loads((P/'F630_EXACT_SINGLE_GHOST_KOSZUL_MINORS.json').read_text())
 R=[]
 for d in T:
    s=d['s'];g=d['flag'];P0=shape(s)
    S=[a for a in coords if all(f>>z&1 for z,f in zip(a,P0))]
    G=[tuple(x)for i,x in enumerate(d['ghost'])if i not in d['forced']]
    if not G:v={'method':'F630 forced all variables zero'}
    else:
       a=prove5(S,G,P0)
       b=prove6(S,G,P0)
       v={'method':'rank4 slice-basis no-spanning ghost perturbation',**a}if a is not None else ({'method':'rank5 commuting-lift invariant Jordan block',**b}if b is not None else None)
    print(s,g,len(S),len(G),v,flush=True)
    R.append(dict(s=s,flag=g,ghost=G,result=v))
 (P/'F631_EXACT_ORDINARY_GHOST_PROFILE_CLOSURE.json').write_text(json.dumps(R,separators=(',',':'))+'\n')
 print(Counter(r['result']['method'] if r['result'] else 'unclosed' for r in R))
