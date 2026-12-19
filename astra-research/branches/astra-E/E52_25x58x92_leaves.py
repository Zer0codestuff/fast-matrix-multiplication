"""Reconstruct, materialize and independently check all seven public E48 leaves."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
from itertools import permutations,product
from hashlib import sha256
import json
from E52_bud_grid_reconstruction import sources
from E48_outer_flag_gauges import read as outer_read
from verify_E33_rank48_seed_and_color_fusion import parse
from compose_E20_exact_rectangular import pack,permute,kron,save
p=Path(__file__).resolve().parent
def shape_exact(T,d):
 E=defaultdict(F)
 for w,V in T:
    for(i,u),(j,v),(k,z)in product(*V):E[i,j,k]+=w*u*v*z
 a,b,c=d;assert {k:v for k,v in E.items()if v}=={(i*b+j,j*c+k,k*a+i):1 for i,j,k in product(*map(range,d))}
def from_catalog(q,n,db):
 for R in db:
    if tuple(sorted(R.get('format',())))!=tuple(sorted(q))or R.get('rank')!=n or R.get('commutative')or R.get('border')or not set(R.get('fields',[]))&{'Q','Z','ZT'}or not R.get('multiplications'):continue
    ix=[tuple(map(int,x.split('=')[0].strip()[1:]))for x in R['elements']];a,c=map(max,zip(*ix))
    b=max(int(k[-1])for y in R['multiplications']for k in parse(y.split('=',1)[1].split(')*(')[0].strip()[1:],'a'))
    d=(a,b,c);assert tuple(sorted(d))==tuple(sorted(q))
    V=[(F(1),[{i*d[(k+1)%3]+j:F(str(v[i,j]))for i,j in product(range(v.rows),range(v.cols))if v[i,j]}for k,v in enumerate(X)])for X in outer_read(d,R)]
    T=pack(d,V);shape_exact(T[1],d)
    h,Z=permute(T,next(pi for pi in permutations(range(3))if tuple(d[i]for i in pi)==q));return h,Z
 raise ValueError(q,n)
def run():
 J=json.load(open(p/'E52-9x15x20-published-bud-grid-cover.json'));db=json.load(open(p.parents[2]/'.local/ref/renew/solven.json'))['schemes']
 n0=(3,3,2);L={n0:from_catalog(n0,15,db)}
 for g in J['groups']:
    q=tuple(g['shape'])
    if q not in L:L[q]=from_catalog(q,g['r'],db)
 (s,T),sr=sources();assert all((u['axis'],u['rows'])==(0,1)for u in J['groups'])
 target=tuple(s[i]*n0[i]for i in range(3));P=kron((s,[T[j]for j in J['other']]),L[n0])[1]
 for g in J['groups']:
    U=g['indices'];q,inners=L[tuple(g['shape'])];Y=[T[j]for j in U];r=len(Y);assert q==(3,3,2*r)
    assert all(H[0]==Y[0][1][0]for w,H in Y)
    block=[]
    for w,G in inners:
        Q=[]
        for j,V in enumerate(G):
            k=(j+1)%3;ii=defaultdict(F)
            for x,v in V:
                a,b=divmod(x,q[k])
                if j==0:f=Y[0][1][0];scale=1
                elif j==1:
                    t,b=divmod(b,n0[k]);scale,h=Y[t];f=h[1]
                else:
                    t,a=divmod(a,n0[j]);_,h=Y[t];f=h[2];scale=1
                for m,z in f:
                    c,d=divmod(m,s[k]);z0=(c*n0[j]+a)*target[k]+d*n0[k]+b;ii[z0]+=v*z*scale
            Q.append(ii)
        block.append((w,Q))
    P.extend(pack(target,block)[1])
 assert len(P)==1604
 save((target,P),'9x15x20_m1604_Q_E52-public-bud-replay.txt.gz')
 a=from_catalog((2,4,5),32,db);b=from_catalog((4,4,4),48,db);h,v=kron(a,b);assert h==(8,16,20)and len(v)==1536
 save((h,v),'8x16x20_m1536_Q_E52-public-kron-replay.txt.gz')
 for f in (p/'E48-public-leaf-cache').glob('*.json'):
    J=json.loads(f.read_text());q=tuple(J['n']);m=J['m'];u=[]
    for i in range(m):
      V=[]
      for k in 'uvw':
        R=J[k+'_sparse'][str(i)]
        V.append({j:F(s)for j,s in zip(R['i'],R['c'],strict=True)})
      u.append((F(1),V))
    h,v=pack(q,u);assert len(v)==m
    save((h,v),f.name.split('-r')[0]+f'_m{m}_Q_E52-Orly-public.txt.gz')
    print(f.name,sha256(f.read_bytes()).hexdigest(),m,flush=True)
 print('all seven materialized',flush=True)
if __name__=='__main__':run()
