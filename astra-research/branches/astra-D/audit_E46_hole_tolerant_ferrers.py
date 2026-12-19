"""Refine E46 by allowing padded rectangle overlap only on structurally zero cells."""
from pathlib import Path
from itertools import product
from functools import lru_cache as memo
from collections import Counter
import json,sys,time
D0=Path(__file__).resolve().parent
E=D0.parent/'astra-E';sys.path.insert(0,str(E))
from E45_adaptive_outer_scan import D,base
from verify_E33_rank48_seed_and_color_fusion import parse

axes=list(product((0,1),repeat=3))
boxes=[(sum(1<<j for j,T in enumerate(axes) if all(x&(1<<a)for x,a in zip(X,T))),X)for X in product((1,2,3),repeat=3)]

def run(N):
 t=time.perf_counter();J=json.load(open(E/f'E45-adaptive-outer-cap{N}.json'));W=J['all'];base(N);A=D.run()
 sources={q['file']:q for q in json.load(open(D0.parents[2]/'.local/ref/renew/solven.json'))['schemes']if q.get('file')}
 previous=json.loads((E/f'E46-ferrers-inner-tail-cap{N}.json').read_text())
 direct={tuple(r['shape']):r['masked']for r in previous['all']}
 print('base',len(A),len(W),'prior Ferrers',len(direct),time.perf_counter()-t,flush=True)
 @memo(None)
 def raw(file,pi,shape):
    Z=sources[file];X=[]
    for rec in Z['multiplications']:
       _,e=rec.split('=',1);aa,bb=e.split(')*(');X.append([parse(aa.strip()[1:],'a'),parse(bb.strip()[:-1],'b'),{}])
    for s in Z['elements']:
       n,f=s.split('=',1);i,j=map(int,n.strip()[1:]);Q=parse(f,'m')
       for k,v in Q.items():X[int(k[1:])-1][2]['c'+str(j)+str(i)]=v
    Y=[]
    for O in X:
      N=[{(int(s[-2])-1,int(s[-1])-1)for s,v in x.items()if v}for x in O]
      R=[]
      for h in range(3):
        a,b=pi[h],pi[(h+1)%3]
        R.append(N[a]if (a+1)%3==b else {(j,i)for i,j in N[b]})
      Y.append(tuple(frozenset(v)for v in R))
    return Y
 @memo(None)
 def masks(file,pi,shape,pat):
    S=[]
    for O in raw(file,pi,shape):
       G=[{(u,v)for i,j in O[k]for u in range(1+pat[k][i])for v in range(1+pat[(k+1)%3][j])}for k in range(3)]
       S.append(sum(1<<j for j,(a,b,c)in enumerate(axes)if (a,b)in G[0]and (b,c)in G[1]and (c,a)in G[2]))
    return tuple(S)
 @memo(None)
 def opts(q,F,holes):
    T={}
    for M,X in boxes:
      H=M&F
      if not H or not holes and H!=M:continue
      L=tuple(sorted(q[i]*bool(v&1)+bool(v&2)for i,v in enumerate(X)));r=A[L]
      if H not in T or (r,M,X)<T[H]:T[H]=r,M,X
    return tuple((H,*d)for H,d in T.items())
 @memo(None)
 def solve(q,F,S,holes):
    if not S:return (0,())
    j=S&-S;best=None
    for H,r,M,X in opts(q,F,holes):
      if not j&H or H&S!=H:continue
      s,R=solve(q,F,S^H,holes);P=(s+r,((X,M,H),*R))
      if best is None or P<best:best=P
    assert best is not None
    return best
 old_wins=[];winners=[]
 for n,R in enumerate(W):
    shape=tuple(R['shape']);q=tuple(min(t)for t in R['partitions']);pat=tuple(tuple(a-b for a in v)for v,b in zip(R['partitions'],q));assert max(max(v)for v in pat)<=1
    m=R['outer'];F=masks(m['file'],tuple(R['outer_permutation']),tuple(m['shape']),pat)
    R0=R1=0;rows=[]
    for U in F:
       old0,L=solve(q,U,U,False)
       h=tuple(sorted(q[j]+max(x[j]for i,x in enumerate(axes)if U&(1<<i))for j in range(3)))
       prior=min(old0,A[h]);now,S=solve(q,U,U,True)
       assert now<=prior,(q,U,now,prior)
       R0+=prior;R1+=now
       rows.append(dict(mask=U,prior=prior,new=now,disjoint_cover=L,hole_tolerant_cover=S))
    assert R0==direct.get(shape,R['adaptive']),(shape,R0,direct.get(shape,R['adaptive']))
    if R1<R0:winners.append(dict(shape=shape,prior=R0,rank=R1,gain=R0-R1,outer=m,partitions=R['partitions'],pi=R['outer_permutation'],rows=rows))
    if n and n%10000==0:print(n,len(winners),time.perf_counter()-t,flush=True)
 for r in W:D.A.put('E45',r['shape'],r['adaptive'])
 for h,v in direct.items():D.A.put('E46-previous',h,v)
 A0=D.run()
 for r in winners:D.A.put('D-E46-hole-tolerant',r['shape'],r['rank'])
 A1=D.run()if winners else A0
 Z=sorted((v-A1[k],k,v,A1[k])for k,v in A0.items()if A1[k]<v)
 winners.sort(key=lambda t:(-t['gain'],t['shape']))
 out=dict(cap=N,scope='same E45 per-shape certified outer allocations; E46 previous scout verbatim recovered',prior_cases=len(W),new_direct=len(winners),propagated=len(Z),winners=winners,top_propagated=list(reversed(Z[-20:])),seconds=time.perf_counter()-t)
 (D0/f'audit_E46_hole_tolerant_ferrers_cap{N}_result.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v for k,v in out.items()if k!='winners'},[(r['shape'],r['gain'])for r in winners[:10]],flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
