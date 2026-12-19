"""Exact signed box circuits on same 51,163 first E45 recipes as D37."""
from pathlib import Path
from itertools import product
from functools import lru_cache as memo
from collections import Counter
import json,sys,time,subprocess
from sympy import Matrix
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
 CIRC={}
 raw0=(D0/'audit_D39_signed_ferrers_all_ideals_data.txt')
 for line in raw0.read_text().splitlines():
    f,k,b,*z=map(int,line.split());CIRC[f]=z[:k];assert len(z[k:])==b
 targets={};Q=[];picks=[]
 for nr,R in enumerate(W):
    shape=tuple(R['shape']);q=tuple(min(t)for t in R['partitions']);pat=tuple(tuple(a-b for a in v)for v,b in zip(R['partitions'],q));assert max(max(v)for v in pat)<=1
    m=R['outer'];F=masks(m['file'],tuple(R['outer_permutation']),tuple(m['shape']),pat)
    R0=0;rows=[]
    for U in F:
       base0,S=solve(q,U,U,True);V=opts(q,U,True)
       key=q,U
       if key in targets:ix=targets[key]
       else:
          J1={h:(r,M,X)for h,r,M,X in V};J=[J1[h]for h in CIRC[U]]
          ix=len(Q);targets[key]=ix;Q.append((key,base0,J))
       R0+=base0;rows.append((ix,base0))
    picks.append((R,R0,rows))
    if nr and nr%10000==0:print('price inputs',nr,len(Q),time.perf_counter()-t,flush=True)
 lines=[' '.join(map(str,(i,F,b,*(r for r,M,X in J))))for i,((q,F),b,J)in enumerate(Q)]
 Z=subprocess.run([str(D0/'audit_D39_signed_ferrers_prices.run'),str(raw0)],input='\n'.join(lines)+'\n',text=True,stdout=subprocess.PIPE,check=True)
 wins={}
 for line in Z.stdout.splitlines():
    i,b,a,S=map(int,line.split());q,F=Q[i][0];B,J=Q[i][1:];assert b==B
    u=[j for j in range(len(J))if S&(1<<j)]
    h=[CIRC[F][j]for j in u];cells=[k for k in range(8)if F&(1<<k)]
    M=Matrix([[int(bool(H&(1<<j)))for H in h]for j in cells]);D0c=Matrix([1]*len(cells))
    V=M.gauss_jordan_solve(D0c)[0];assert all(V) and M*V==D0c and sum(J[k][0]for k in u)==a
    wins[i]=dict(base=b,rank=a,mask=F,layer_base=q,boxes=[dict(weight=str(w),live=X,raw=J[k][1],axis_masks=J[k][2],rank=J[k][0])for w,X,k in zip(V,h,u,strict=True)])
 print('unique rank weight systems',len(Q),'signed winners',len(wins),time.perf_counter()-t,flush=True)
 gain=[];H0={}
 for R,R0,rows in picks:
    k=tuple(R['shape']);H0[k]=R0
    Y=[(j,wins[ix])for j,(ix,b)in enumerate(rows)if ix in wins]
    if not Y:continue
    V=sum(x['base']-x['rank']for j,x in Y)
    gain.append(dict(shape=k,prior=R0,rank=R0-V,gain=V,outer=R['outer'],partitions=R['partitions'],pi=R['outer_permutation'],rows=Y))
 for h,v in H0.items():D.A.put('D37-Ferrers-hole-tolerant',h,v)
 A0=D.run()
 for r in gain:D.A.put('D39-Ferrers-signed',r['shape'],r['rank'])
 A1=D.run()if gain else A0
 S=sorted((v-A1[k],k,v,A1[k])for k,v in A0.items()if A1[k]<v)
 gain.sort(key=lambda t:(-t['gain'],t['shape']))
 out=dict(cap=N,cases=len(W),price_systems=len(Q),distinct_signed_winners=len(wins),new_direct=len(gain),propagated=len(S),winners=gain,top_propagated=list(reversed(S[-20:])),seconds=time.perf_counter()-t)
 (D0/f'audit_D39_signed_ferrers_cap{N}_result.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v for k,v in out.items()if k!='winners'},[(r['shape'],r['gain'])for r in gain[:10]],flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
