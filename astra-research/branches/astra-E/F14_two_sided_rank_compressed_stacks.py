"""Lossless rank of concatenated independent input-column maps inside a grouped leaf."""
from pathlib import Path
from collections import defaultdict,Counter
from functools import lru_cache as memo
from itertools import product
from time import perf_counter
from fractions import Fraction as F
import json,sys
from flint import fmpq_mat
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
    @memo(None)
    def dims(i,j,G,outs,rows,cols):
       Q,V,M=data(i);b,c=(j+1)%3,(j+2)%3
       assert all(0<=t<len(V)for t in G)
       # All rows in the base panel. If there is a row tail, append its
       # coefficient map as a second independent block of coordinates.
       slot=[(t,bool(outs and M[t][j][0]&outs and M[t][j][1]&outs),bool(rows and M[t][b][0]&rows and M[t][b][1]&rows),bool(cols and M[t][c][0]&cols and M[t][c][1]&cols))for t in G]
       def pieces(t,aa,bb,tail):
           W=V[t][b];P=[w if not tail or cols>>(u%Q[c])&1 else 0 for u,w in enumerate(W)]
           if rows:P+= [w if bb and rows>>(u//Q[c])&1 else 0 for u,w in enumerate(P)]
           W=V[t][c];Z=[w if not tail or cols>>(u//Q[j])&1 else 0 for u,w in enumerate(W)]
           if outs:Z+= [w if aa and outs>>(u%Q[j])&1 else 0 for u,w in enumerate(Z)]
           # First, normalized common A is used in the wider product; keep
           # this slot's scalar on the output map when ranking the dyad sum.
           r=next(w for w in V[t][j]if w)
           return [str(w)for w in P],[str(w*r)for w in Z]
       def rank(terms,tail):
           if not terms:return 0
           B,C=zip(*(pieces(t,aa,bb,tail)for t,aa,bb,cc in terms))
           P,Q=fmpq_mat(B),fmpq_mat(C);u,v=P.rank(),Q.rank()
           if max(u,v)==len(terms):return min(u,v)
           return (P.transpose()*Q).rank()
       I=[x for x in slot if x[-1]]
       return rank(slot,False),rank(I,True),len(I)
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
    A={};G=Counter()
    for J0 in X['wins']:
       a=J0['outer_id'];Q,V,M=data(a);S=J0['dims'];L=[S[k]//Q[k]for k in range(3)];H=[(1<<(S[k]%Q[k]))-1 for k in range(3)]
       w=J0['rank'];E=[]
       for j,U,K,r in J0['groups']:
          b,c=(j+1)%3,(j+2)%3; l,h,p0=dims(a,j,tuple(U),H[j],H[b],H[c]);C0=l*L[c]+h
          assert K[c]==len(U)*L[c]+p0
          if C0==K[c]:continue
          assert C0>0
          K0=list(K);K0[c]=C0;r0=D[tuple(sorted(K0))];assert r0<=r
          G['compressed slots']+=1
          G[f'{len(U)},{p0}->{l},{h}']+=1
          if r0<r:w-=r-r0;E.append(dict(axis=j,original=U,old=K,new=K0,old_rank=r,new_rank=r0,base_rank=l,tail_rank=h))
       if not E:continue
       k=tuple(sorted(S));v=dict(target=S,orig=J0['rank'],rank=w,object=J0,source=J[a]['file'],compress=E)
       if k not in A or w<A[k]['rank']:A[k]=v
    Y=sorted(A.values(),key=lambda z:z['orig']-z['rank'],reverse=True)
    Z=dict(n=N,wins=len(Y),stats=G,max=Y[:10],all=Y,sec=perf_counter()-tm)
    (p/f'F14-TWO-SIDED-COMPRESSED-STACKED-TAILS-cap{N}.json').write_text(json.dumps(Z,indent=2)+'\n')
    print({k:v for k,v in Z.items()if k not in ('all','max')},flush=True)
    for q in Y[:8]:print(q['target'],q['orig'],q['rank'],q['source'],q['compress'],flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
