#!/usr/bin/env python3
"""Two jointly necessary pinned affine squares with common edge and independent directions."""
import argparse,json,subprocess
from itertools import product,combinations
from functools import reduce as fold
from pathlib import Path
from collections import Counter
from strassen_nested_quota4_nine_code_sat import bits,xor,dy,kron,echelon,reduce
from pair49_n13_deep_exact_sat import CNF
from finite_membership_bdd import encode as bdd
P=Path('.').resolve()
p=argparse.ArgumentParser();p.add_argument('case',type=int);p.add_argument('anchor',type=int);p.add_argument('--outerprojection',action='store_true');p.add_argument('--seconds',type=int,default=25);p.add_argument('--cov',type=int);p.add_argument('--bdd',action='store_true');p.add_argument('--proof',action='store_true');p.add_argument('--conflicts',type=int,default=3000000);cfg=p.parse_args()
H=[z for z in json.load(open('strassen_nested_quota4_nine_cap_plane_geometry_projection_m0.json' if cfg.outerprojection else 'strassen_nested_quota4_nine_cap_plane_geometry_m0.json')) if z[:2]==[cfg.case,cfg.anchor]];assert len(H)==1
_,_,E,ell,R,L=H[0];assert R
rest=R[:];hset=[]
while rest:
 C=Counter(k for x in rest for k in bits(x));b=min(C,key=lambda k:(-C[k],k));rest=[x for x in rest if not x>>b&1];hset.append(b)
assert all(any(r>>v&1 for v in hset) for r in R)
if cfg.cov is not None:hset=[cfg.cov]
H2=sorted(set(v for r in R if any(r>>u&1 for u in hset) for v in bits(r)))
assert H2
hs=[hset,H2]
O=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in')]
F=O[:7];G=[list(zip(row[::3],row[1::3],row[2::3])) for row in O[8:]]
A=[t[1:] for l in open('strassen_nested_quota4_nine_cap_anchors_m0.txt') if (t:=list(map(int,l.split())))[0]==cfg.case];a,b,c,d,p0,*m=A[cfg.anchor]
foot=json.load(open('strassen_nested_quota3_nine_d5_geometry_m0.json'))['orbits'][cfg.case][0]
choices=[[g for g in bits(mask) if set(bits(f))<=set(c for a,b,c in G[g])] for f,mask in zip(foot,m,strict=True)];assert all(choices)
S=[(e,p) for e in range(7) for p in bits(foot[e])]
J=[]
for e,p in S:
 u=kron(F[e][2],p)
 if len(echelon(J+[u]))>len(J):J.append(u)
assert len(J)==5
B=echelon(J);on=[reduce(B,kron(F[e][2],p))[1] for e,p in S];assert sum(((ell&v).bit_count()%2)<<j for j,v in enumerate(on))==p0
O0=echelon(dy(a,b,4) for a,b,c in F);ON=[reduce(O0,1<<i) for i in range(16)]
I0=[echelon(dy(x,y,4) for x,y,z in gg) for gg in G];IN=[[reduce(B,1<<i) for i in range(16)] for B in I0]
C=CNF(native=not cfg.proof)
Ys=[[C.new() for t in hh] for hh in hs]
for Y in Ys:
 C.add(*Y)
 for i,j in combinations(Y,2):C.add(C.NEG(i),C.NEG(j))
X=[[[C.new() for i in range(16)] for j in range(2)] for t in range(5)]
for u in X:
 for j in range(2):C.add(*u[j])
for u in X:
 for A0,B0 in ((a,b),(c,d)):
  for W0,x in zip(u,(A0,B0),strict=True):C.add(*[C.NEG(y) if x>>i&1 else y for i,y in enumerate(W0)])
for x,y in combinations(X,2):
 for U,V in zip(x,y,strict=True):C.add(*[C.XOR(u,v) for u,v in zip(U,V,strict=True)])
Z=[[C.AND(t[0][j],t[1][k]) for j,k in product(range(16),repeat=2)] for t in X]
C0=dy(a,b);C1=dy(c,d)
assert a!=c and b!=d and C0!=C1
q=[[] for _ in range(5)];KK=[[[None]*16 for e in F] for _ in range(2)]
SQ=((0,1,2),(0,3,4))
for i,j in product(range(4),repeat=2):
 def pix(h):
  u,v=divmod(h,4);return (4*i+u)*16+4*j+v
 for h in range(16):
  if h in O0:continue
  sl=[pix(k) for k,(w,t) in enumerate(ON) if w>>h&1]
  kk=sum((C0>>p)&1 for p in sl)%2
  for ids in SQ:C.assert_parity([Z[k][p] for k in ids for p in sl],bool(kk))
  for k,W in enumerate(Z):
   t=C.new();C.assert_parity([t,*[W[p] for p in sl]],bool(kk));q[k].append(t)
 for e in range(7):
  sl=[pix(k) for k,(a,b) in enumerate(ON) if b>>e&1]
  for K,ids in zip(KK,SQ,strict=True):
   w=C.new();K[e][4*i+j]=w
   C.assert_parity([w,*[Z[k][p] for k in ids for p in sl]],bool(sum((C0>>p)&1 for p in sl)%2))
# The four plane points have pairwise distinct relaxed labels in the injective direction case.
for row in q:C.add(*row)
for x,y in combinations(q,2):C.add(*[C.XOR(a,b) for a,b in zip(x,y,strict=True)])
C.add(*[C.XOR(C.XOR(a,b),d) for a,b,d in zip(q[0],q[1],q[3],strict=True)])
T={}
for e in range(7):
 U={g:C.new() for g in choices[e]};T[e]=U;C.add(*U.values())
 for a0,b0 in combinations(U.values(),2):C.add(C.NEG(a0),C.NEG(b0))
 for g,v in U.items():
  for K,hh,Y in zip(KK,hs,Ys,strict=True):
   for j in range(16):
    X0=[K[e][k] for k,(p0,q0) in enumerate(IN[g]) if p0>>j&1]
    if X0:
     z=C.new();C.assert_parity([z,*X0],False);C.add(C.NEG(v),C.NEG(z))
   for z0,u in ((p0,on[S.index((e,p0))]) for p0 in bits(foot[e])):
    idx=next(j for j,(a,b,c) in enumerate(G[g]) if c==z0)
    z=C.new();C.assert_parity([z,*[K[e][k] for k,(p0,q0) in enumerate(IN[g]) if q0>>idx&1]],False)
    for w,y in zip(hh,Y,strict=True):C.add(C.NEG(v),C.NEG(y),z if (w&u).bit_count()%2 else C.NEG(z))
 if cfg.bdd:
  allowed={}
  for g in choices[e]:
   native=[dy(a,b,4) for a,b,c in G[g]];inds=[next(j for j,(a,b,c) in enumerate(G[g]) if c==k) for k in bits(foot[e])]
   for v in range(128):
    p0=sum(((v>>j)&1)<<i for i,j in enumerate(inds));z=xor(native[j] for j in bits(v))
    allowed.setdefault(p0,set()).add(z)
  uu=[on[S.index((e,k))] for k in bits(foot[e])]
  def local(w):return sum(((u&w).bit_count()%2)<<j for j,u in enumerate(uu))
  for K,hh,Y in zip(KK,hs,Ys,strict=True):
   leads={p0:bdd(C,K[e],values) for p0,values in allowed.items() if any(local(w)==p0 for w in hh)}
   for w,v in zip(hh,Y,strict=True):C.add(C.NEG(v),leads.get(local(w),False))

valid={}
for x,V in L:
 valid[tuple(x)]=[0]*32
 for r in V:
  for v in bits(r):valid[tuple(x)][v]|=r^(1<<v)
for v,z in zip(hset,Ys[0],strict=True):
 M=0
 for r in R:
  if r>>v&1:M|=r^(1<<v)
 C.add(C.NEG(z),*[x for u,x in zip(H2,Ys[1],strict=True) if M>>u&1])
for ell0 in product(*(choices[e] for e in E)):
 for w,v in zip(hset,Ys[0],strict=True):
  M=valid.get(ell0,[0]*32)[w]
  C.add(C.NEG(v),*[C.NEG(T[e][x]) for e,x in zip(E,ell0,strict=True)],*[y for u,y in zip(H2,Ys[1],strict=True) if M>>u&1])
stem=P/f'strassen_nested_quota4_nine_cap_two_planes_g{cfg.case}_a{cfg.anchor}_{cfg.cov if cfg.cov is not None else "hitting"}'
if cfg.bdd:stem=stem.with_name(stem.name+"_bdd")
if cfg.outerprojection:stem=stem.with_name(stem.name+"_projection")
if cfg.proof:stem=stem.with_name(stem.name+"_proof")
file=stem.with_suffix('.cnf' if cfg.proof else '.xcnf')
ls=[" ".join(map(str,x+[0])) for x in C.clauses]+["x"+" ".join(map(str,[R[0] if z else -R[0],*R[1:],0])) for R,z in C.xors];file.write_text(f'p cnf {C.n} {len(ls)}\n'+'\n'.join(ls)+'\n')
print(cfg.case,cfg.anchor,'covariances',hset,'counts',C.n,len(C.clauses),len(C.xors),flush=True)
if cfg.proof:
 from pysat.solvers import Cadical195
 with Cadical195(bootstrap_with=C.clauses,with_proof=True) as S0:
  S0.conf_budget(cfg.conflicts);z=S0.solve_limited();model=S0.get_model() if z else None
  if z is False:
   q=stem.with_suffix('.drat');q.write_text('\n'.join(S0.get_proof())+'\n');c=subprocess.run([str((P.parent.parent/'rank48-public/proofs/drat-trim.run').resolve()),str(file),str(q)],capture_output=True,encoding='utf-8');assert 's VERIFIED' in c.stdout;c.check_returncode();stem.with_suffix('.check.log').write_text(c.stdout)
  rep='proof solver '+str(z)+'\n'
else:
 lst=[x for x in (P.parent.parent/'sat-local/cms/build').rglob('cryptominisat5') if x.is_file()];assert len(lst)==1
 try:
  run=subprocess.run([str(lst[0].resolve()),'--verb=0','--threads=1','--maxtime='+str(cfg.seconds),str(file)],capture_output=True,encoding='utf-8',timeout=cfg.seconds+15);rep=run.stdout+run.stderr
 except subprocess.TimeoutExpired as e:rep=(e.stdout.decode() if isinstance(e.stdout,bytes) else (e.stdout or ''))+'\ns UNKNOWN\n'
 z=True if 's SATISFIABLE' in rep else False if 's UNSATISFIABLE' in rep else None
 model=[int(x) for l in rep.splitlines() if l.startswith('v ') for x in l.split()[1:] if int(x)>0] if z else None
stem.with_suffix('.log').write_text(rep)
witness=None
if z:
 M=set(v for v in model if v>0)
 W=[(sum(1<<j for j,v in enumerate(x) if v in M),sum(1<<j for j,v in enumerate(y) if v in M)) for x,y in X]
 g=[next(k for k,v in T[e].items() if v in M) for e in range(7)]
 V=[next(x for x,y in zip(hh,Y,strict=True) if y in M) for hh,Y in zip(hs,Ys,strict=True)]
 assert len({x for x,y in [(a,b),(c,d),*W]})==len({y for x,y in [(a,b),(c,d),*W]})==7
 swap=lambda a:sum(1<<(4*(j%4)+j//4) for j in bits(a))
 native=echelon([dy(kron(A,x),kron(B,y)) for (A,B,C),j in zip(F,g,strict=True) for x,y,z0 in G[j]])
 for ids,v in zip(SQ,V,strict=True):
  Q=xor(dy(swap(x),swap(y)) for x,y in [(a,b),*[W[k] for k in ids]]);res,inc=reduce(native,Q);assert not res
  for e,k in S:
   j=next(j for j,(a,b,c) in enumerate(G[g[e]]) if c==k);assert (inc>>(7*e+j)&1)==((on[S.index((e,k))]&v).bit_count()%2)
 witness={'factors_inner_major':W,'gauges':g,'covariances':V}
stem.with_suffix('.json').write_text(json.dumps({'sat':z,'case':cfg.case,'anchor':cfg.anchor,'covariances':hset,'witness':witness,'verified_proof':cfg.proof and z is False},separators=(',',':'))+'\n')
print('exact status',z,flush=True)
