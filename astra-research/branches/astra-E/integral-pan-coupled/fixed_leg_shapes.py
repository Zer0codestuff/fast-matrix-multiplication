#!/usr/bin/env python3
from collections import defaultdict,Counter
from itertools import product,permutations
from fractions import Fraction as Q
import hashlib,gzip,sys,json
from merge_sparse_zero import read
def reduce_sign(M):
    def one(M):
        D=[];G={}
        for R in M:
            q=next((x for x in R if x),0)
            if not q:D.append((0,None));continue
            s=q//abs(q);key=tuple(s*x for x in R)
            if key not in G:G[key]=len(G)
            D.append((s,G[key]))
        return list(G),D
    A,r=one(M)
    C,c=one(zip(*A))
    return list(zip(*C)),r,c
def scan(f,a):
 with gzip.open(f,'rt')as z:n,U=read(z)
 G=defaultdict(list);K=Counter();S={}
 for s,W in U:G[W[a]].append((s,dict(W[(a+1)%3]),dict(W[(a+2)%3])))
 for key,L in G.items():
    if len(L)==1:continue
    A=sorted(set().union(*(Y for _,Y,_ in L)));B=sorted(set().union(*(Z for _,_,Z in L)))
    M=[[sum(s*Y.get(i,0)*Z.get(j,0)for s,Y,Z in L)for j in B]for i in A]
    if max((abs(x) for Z in M for x in Z),default=0)>=len(L):continue
    D,R,C=reduce_sign(M)
    if not D:continue
    shape=(len(L),len(D),len(D[0]))
    K[shape]+=1
    S.setdefault(shape,Counter())[tuple(D)]+=1
 print(json.dumps(dict(leg=a,distribution={str(k):x for k,x in K.items()},examples={str(k):[{ 'freq':i,'M':m}for m,i in v.items()]for k,v in S.items()})))
if __name__=='__main__':
 for a in range(3):scan(sys.argv[1],a)
