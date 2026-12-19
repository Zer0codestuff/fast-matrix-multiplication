"""Cross-slot matrix rectangle joins on two projective outer factor modes."""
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
        U=J[i];Q=U['shape'];V=outer_read(Q,db[U['file']]);R=[]
        for W in V:
           X=[]
           for v in W:
              L=[F(str(w))for w in v];r=next(w for w in L if w)
              X.append(tuple(w/r for w in L))
           R.append(X)
        K=[]
        for a in range(3):
           b=(a+1)%3;an={};bn={};E=defaultdict(dict)
           for t,V0 in enumerate(R):
               u=an.setdefault(V0[a],len(an));v=bn.setdefault(V0[b],len(bn))
               if v not in E[u]:E[u][v]=[]
               E[u][v].append(t)
           for u,v in combinations(E,2):
               I=set(E[u]);L=set(E[v])
               for r in I&L:
                  for s in (I|L)-{r}:
                     if s in I&L and s<r:continue
                     rows=(E[u][r]+E[u].get(s,[]),E[v][r]+E[v].get(s,[]))
                     cols=(E[u][r]+E[v][r],E[u].get(s,[])+E[v].get(s,[]))
                     J0=sorted(rows[0]+rows[1])
                     K.append((a,J0,rows,cols))
        return Q,U['masks'],K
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
       a=W['outer_id'];Q,M,V=data(a);S=W['dims'];L=[S[k]//Q[k]for k in range(3)];H=[(1<<(S[k]%Q[k]))-1 for k in range(3)]
       E=[tuple(L[j]+bool(H[j]&U[j][0] and H[j]&U[j][1])for j in range(3))for U in M]
       parts={t:r for r,(l,U,K,c)in enumerate(W['groups'])for t in U}
       terms=[rank(K)for K in E];X0=[-c+sum(terms[t]for t in U)for l,U,K,c in W['groups']];F0=[]
       for j,U,A0,B0 in V:
           b,c=(j+1)%3,(j+2)%3
           H0=[0,0,0];H0[j]=sum(max(E[t][j]for t in a)for a in A0);H0[b]=max(E[t][b]for t in U);H0[c]=sum(max(E[t][c]for t in a)for a in B0)
           r=rank(H0);s=sum(terms[t]for t in U)-r
           if s<=0:continue
           G[f'incidence{len(U)}']+=1
           collide={parts[t]for t in U if t in parts};s-=sum(X0[k]for k in collide)
           if s<=0:continue
           G['beats selected groups']+=1
           F0.append(dict(axis=j,original=U,left=A0,right=B0,shape=H0,rank=r,total=s))
       if not F0:continue
       F0.sort(key=lambda t:-t['total']);w=W['rank'];best=[F0[0]];w-=best[0]['total']
       h=tuple(sorted(S));Z=dict(target=S,rank=w,prev=W['rank'],outer=J[a]['file'],cross=best,raw=W)
       if h not in A or w<A[h]['rank']:A[h]=Z
    E=sorted(A.values(),key=lambda z:z['prev']-z['rank'],reverse=True)
    (p/f'F20-BICLIQUE-GROUPS-cap{N}.json').write_text(json.dumps(dict(wins=len(E),stats=G,all=E,secs=perf_counter()-tm),indent=2)+'\n')
    print(G,'wins',len(E),'sec',perf_counter()-tm,flush=True)
    for z in E[:10]:print(z['target'],z['prev'],z['rank'],z['outer'],z['cross'],flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
