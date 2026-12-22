#!/usr/bin/env python3
"""Independent per-coordinate Palm-style Pan correction tensor and exact field flattenings."""
from signed_uneven import L,H,sh
import numpy as np
from itertools import combinations,product
import json
def perfect(v):
    if not v:yield ();return
    for j in v[1:]:
        for Z in perfect([k for k in v[1:]if k!=j]):yield ((v[0],j),)+Z

def tensors(P):
    K=[]
    for i,(r,t) in enumerate(P):
        A,B,C=[[list(y)+[0]*3 for y in z]for z in zip(*L)]
        e=[int(j==4+i)for j in range(7)]
        K.append([list(A[r]),e,list(C[t])]) # fixed A_r C_t
        K.append([list(A[t]),list(B[r]),e]) # fixed A_t B_r
        K.append([e,list(B[t]),list(C[r])]) # fixed B_t C_r
    return K

def koszul(R,a,p):
    R=[t[a:]+t[:a]for t in R]
    I=list(combinations(range(7),p));J={v:i for i,v in enumerate(combinations(range(7),p+1))}
    F=np.zeros((len(J)*7,len(I)*7),dtype=np.int64)
    for x,y,z in R:
        s=np.outer(z,y)
        for t,I0 in enumerate(I):
            for i,c in enumerate(x):
                if not c or i in I0:continue
                h=J[tuple(sorted((*I0,i)))];sg=(-1)**sum(j<i for j in I0)
                F[7*h:7*h+7,7*t:7*t+7]+=sg*c*s
    return F
def rank(A,p=65521):
    M=A.copy()%p;q=0
    for j in range(M.shape[1]):
        js=np.where(M[q:,j])[0]
        if not len(js):continue
        i=q+int(js[0]);M[[q,i]]=M[[i,q]]
        d=pow(int(M[q,j]),-1,p)
        M[q+1:,j:]=(M[q+1:,j:]-np.outer((M[q+1:,j]*d)%p,M[q,j:]))%p
        q+=1
        if q==len(M):break
    return q
def main():
    out=[];runtime=0
    for h in range(7):
      ct=[]
      for P in perfect([a for a in range(7)if a!=h]):
        for d in product((False,True),repeat=3):
            Q=tuple(v[::-1]if w else v for w,v in zip(d,P))
            T=tensors(Q)
            # If p=1 is inconclusive, try p=2 for each rotated leg.
            ranks=[]
            for a,p in product(range(3),(1,2)):
                v=rank(koszul(T,a,p));ranks.append((a,p,v))
                if v>(48 if p==1 else 120):break
            ct.append(dict(pairs=Q,ranks=ranks,certifies_rank9=any(v>(48 if p==1 else 120)for a,p,v in ranks)))
      print(h,sum(y['certifies_rank9']for y in ct),len(ct),flush=True);out+=ct
    p=H/'correction-packet-840.json';p.write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(p,sh(p),flush=True)
if __name__=='__main__':main()
