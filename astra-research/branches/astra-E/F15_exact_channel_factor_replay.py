"""Verifies the actual sparse physical B/C channel maps, not just a width count."""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import product,accumulate
from fractions import Fraction as F
import sys,json,time
from sympy import Matrix
from flint import fmpq_mat
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
p=Path(__file__).parent
def run(S):
    J=json.load(open(p/'F03-OUTER-COMMON-GROUPING-cap64-mode1.json'))['sources']
    H=json.load(open(p/'F14-TWO-SIDED-COMPRESSED-STACKED-TAILS-cap64.json'))['all']
    Z=next(u for u in H if tuple(u['target'])==S);W=J[Z['object']['outer_id']];Q=tuple(W['shape'])
    R=next(q for q in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if q.get('file')==W['file'])
    T=[tuple([(u//Q[(j+1)%3],u%Q[(j+1)%3],F(str(v)))for u,v in enumerate(list(V))if v]for j,V in enumerate(U))for U in outer_read(Q,R)]
    P=[[(S[j]//Q[j])+int(u<S[j]%Q[j])for u in range(Q[j])]for j in range(3)]
    O=[list(accumulate((0,*A)))for A in P]
    E=[tuple(min(max(P[j][u]for u,v,s in X[j]),max(P[j][v]for u,v,s in X[(j+2)%3]))for j in range(3))for X in T]
    V0=defaultdict(F)
    for X in T:
       for ((i,j,a),(s,k,b),(t,u,c))in product(*X):V0[i,j,s,k,t,u]+=a*b*c
    assert {q:v for q,v in V0.items()if v}=={(i,j,j,k,k,i):1 for i,j,k in product(*map(range,Q))}
    ans=[];tm=time.perf_counter()
    for x in Z['compress']:
       a=x['axis'];b,c=(a+1)%3,(a+2)%3;G=x['original'];A,B,C=x['old'][a],x['old'][b],x['old'][c]
       F0=[]
       for t in G:
          scalar=T[t][a][0][2]
          for r in range(E[t][c]):
             X={};Y={}
             for k in range(E[t][b]):
                 for i,j,w in T[t][b]:
                     if k<P[b][i] and r<P[c][j]:
                         key=(k,(O[b][i]+k)*S[c]+O[c][j]+r);X[key]=w
             for k in range(E[t][a]):
                 for i,j,w in T[t][c]:
                     if r<P[c][i] and k<P[a][j]:
                         key=(k,(O[c][i]+r)*S[a]+O[a][j]+k);Y[key]=w*scalar
             F0.append((X,Y,t,r))
       assert len(F0)==C
       out=[];rank=0
       for r in range(max(E[t][c]for t in G)):
          F1=[(X,Y,t)for X,Y,t,u in F0 if r==u]
          ix=sorted({i for X,Y,t in F1 for i in X});jx=sorted({j for X,Y,t in F1 for j in Y})
          U=Matrix([[X.get(i,0)for X,Y,t in F1]for i in ix]);V=Matrix([[Y.get(j,0)for X,Y,t in F1]for j in jx])
          G0=U*V.transpose();_,J0=G0.rref()
          if len(J0)==len(F1):
              rank+=len(J0);continue
          B0=G0[:,list(J0)];_,I0=B0.transpose().rref();L=B0.extract(list(I0),range(len(J0))).inv()
          C0=L*G0.extract(list(I0),range(len(jx)));assert B0*C0==G0
          H1=dict(r=r,terms=[t for X,Y,t in F1],rank=len(J0),which_B=ix,which_C=jx,
                  B=[[(j,str(w))for j,w in zip(ix,R)if w]for R in B0.transpose().tolist()],
                  C=[[(j,str(w))for j,w in zip(jx,R)if w]for R in C0.tolist()])
          out.append(H1);rank+=len(J0)
       assert rank==x['new'][c],(S,x,rank)
       ans.append(dict(group=G,old=C,new=rank,compressed_tail_certificates=out,full_leaf_before=x['old'],full_leaf_after=x['new']))
    R0=dict(target=S,source=W['file'],outer_equations=(Q[0]*Q[1]*Q[2])**2,record=ans,rank_before=Z['orig'],rank_after=Z['rank'],seconds=time.perf_counter()-tm)
    (p/f'F15-CHANNEL-FACTORIZATION-{"x".join(map(str,S))}.json').write_text(json.dumps(R0,indent=2)+'\n')
    print({k:v if k!='record'else[{q:y for q,y in h.items()if q!='compressed_tail_certificates'}for h in v]for k,v in R0.items()},flush=True)
if __name__=='__main__':run(tuple(map(int,sys.argv[1:])))
