#!/usr/bin/env python3
from itertools import product
from ternary_pan import U,V,W
import json
I=1
def mul(A,B):return tuple(sum(A[2*i+k]*B[2*k+j]for k in range(2))for i,j in product(range(2),repeat=2))
def inv(A):
 a,b,c,d=A;s=a*d-b*c
 if abs(s)==1:return tuple(s*x for x in (d,-b,-c,a))
def sg(A):return next(x for x in A if x)
def main():
 G=[A for A in product((-1,0,1),repeat=4)if inv(A)and sg(A)==1]
 poss={}
 for a,b,c in product(range(len(G)),repeat=3):
    K=[G[a],G[b],G[c]]
    R=[[mul(mul(K[i],M),inv(K[(i+1)%3]))for M in L]for i,L in enumerate((U,V,W))]
    if any(abs(x)>1 for L in R for M in L for x in M):continue
    D=[]
    for h in range(2):
      j=(0,3)[h]
      for free in range(3):
       o,p=(free+1)%3,(free+2)%3
       for t in range(7):
        a,b=R[o][t],R[p][t]
        if sum(map(abs,a))==sum(map(abs,b))==1 and a[j] and b[j]:
          D.append((h,free,a[j]*b[j]*R[free][t][j],t))
    if not D:continue
    k=repr(sorted(D))
    poss[k]=dict(contacts=D,G=K,legs=R)
 print(len(G),len(poss),max(len(x['contacts'])for x in poss.values()))
 W0=list(poss.values())
 print('counts +/-',sum(1 for q in W0 if any(x[2]==-1 for x in q['contacts'])),sum(1 for q in W0 if any(x[2]==1 for x in q['contacts'])))
 for q in W0[:10]:print(q['contacts'])
 open('receiver-palette.json','w').write(json.dumps(W0,separators=(',',':'))+'\n')
if __name__=='__main__':main()
