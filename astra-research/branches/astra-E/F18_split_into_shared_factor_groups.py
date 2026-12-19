"""Outer rank-plus via two exact rays, judged only after ragged leaf grouping."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict,Counter
from itertools import combinations
from functools import lru_cache as memo
from time import perf_counter
import json,sys
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
p=Path(__file__).parent
def run(N):
    tm=perf_counter();X=json.load(open(p/f'F03-OUTER-COMMON-GROUPING-cap{N}-mode1.json'));J=X['sources']
    db={q['file']:q for q in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if q.get('file')}
    @memo(None)
    def data(i):
        U=J[i];Q=U['shape'];V=outer_read(Q,db[U['file']])
        return Q,tuple(tuple(tuple(F(str(v))for v in T[k])for k in range(3))for T in V),U['masks']
    @memo(240000)
    def relation(i,j,h,k,s):
        Q,V,M=data(i);A,B,C=V[h][j],V[k][j],V[s][j]
        a0=next(u for u,v in enumerate(A)if v)
        for p0 in range(len(B)):
           D=A[a0]*B[p0]-B[a0]*A[p0]
           if not D:continue
           u=(C[a0]*B[p0]-B[a0]*C[p0])/D;v=(A[a0]*C[p0]-A[p0]*C[a0])/D
           if u and v and all(u*a+v*b==c for a,b,c in zip(A,B,C,strict=True)):return str(u),str(v)
           return None
        return None
    Qn=96
    D={K:int(r)for r,K in zip((p/'E48-rank-table-expanded_astra-adaptive-cap96.txt').read_text().split(),((a,b,c)for a in range(1,Qn+1)for b in range(a,Qn+1)for c in range(b,Qn+1)),strict=True)}
    for nm in ['E48-gauged-outer-expanded_astra-cap96.json','E49-strassen-unbalanced-expanded_astra-d10-cap96.json','E50-all-unbalanced-outer-expanded_astra-d5-cap96.json']:
        for W in json.load(open(p/nm))['winners']:
           h,r=(tuple(W['shape']),W['gauged'])if isinstance(W,dict)else(tuple(W[:3]),W[4]);D[h]=min(D[h],r)
    for d in range(5,48):
       R=(8*d**3+54*d*d+76*d+9)//3
       for k in range(1,d-3):
          q=(2*d-k,2*d+1,2*d+1);r=R-2*d*d-6*d-k*(8*d+k)-k*(k-1)*(k-2)//3
          D[q]=min(D[q],r)
    def rank(K):
       q=tuple(sorted(K))
       return D.get(q,10**9)
    A={};G=Counter()
    for W in X['wins']:
       a=W['outer_id'];Q,V,M=data(a);S=W['dims'];L=[S[k]//Q[k]for k in range(3)];H=[(1<<(S[k]%Q[k]))-1 for k in range(3)]
       E=[tuple(L[j]+bool(H[j]&U[j][0] and H[j]&U[j][1])for j in range(3))for U in M]
       parts={j:[(r,U,K,c)for r,(l,U,K,c)in enumerate(W['groups'])if l==j]for j in range(3)}
       K=set(t for j,U,e,r in W['groups']for t in U);F0=[]
       for s in range(len(V)):
           if s in K:continue
           p0=rank(E[s])
           for j in range(3):
               c=(j+2)%3
               def newprice(U,K,cost):
                  Z=tuple(E[s][i]+K[i] if i==c else max(E[s][i],K[i])for i in range(3))
                  return rank(Z)-cost,Z
               B=[]
               for r,U,K0,f in parts[j]:
                  d,q=newprice(U,K0,f)
                  if d>=p0:continue
                  B.append((r,U,d,q))
               for (r,U,x,k),(r0,V0,y,h)in combinations(B,2):
                   if x+y>=p0:continue
                   G['capacity-candidate']+=1
                   coeff=relation(a,j,U[0],V0[0],s)
                   if coeff:
                       G['exact clone']+=1
                       F0.append(dict(axis=j,original=s,left=(r,k,x),right=(r0,h,y),coeff=coeff,total=p0-x-y))
       if not F0:continue
       F0.sort(key=lambda t:-t['total']);w=W['rank'];best=[]
       fixed=set();used=set()
       for t in F0:
           i=t['original'];j,k=t['left'][0],t['right'][0]
           if i in fixed or j in used or k in used:continue
           fixed.add(i);used.update((j,k));w-=t['total'];best.append(t)
       h=tuple(sorted(S));Z=dict(target=S,rank=w,prev=W['rank'],outer=J[a]['file'],clones=best,raw=W)
       if h not in A or w<A[h]['rank']:A[h]=Z
    E=sorted(A.values(),key=lambda z:z['prev']-z['rank'],reverse=True)
    (p/f'F18-SPLIT-INTO-GROUPS-cap{N}.json').write_text(json.dumps(dict(wins=len(E),stats=G,all=E,secs=perf_counter()-tm),indent=2)+'\n')
    print(G,'wins',len(E),'sec',perf_counter()-tm,flush=True)
    for z in E[:10]:print(z['target'],z['prev'],z['rank'],z['outer'],z['clones'],flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
