#!/usr/bin/env python3
"""Exact 8-term binary completion with 9 omissions, one instantiated nested gauge layout."""
import argparse,json,sys,subprocess
from itertools import product,combinations
from pathlib import Path
from pair49_n13_deep_exact_sat import CNF
P=Path('.').resolve()
def bits(u):
 while u:
  j=u&-u;u^=j
  yield j.bit_length()-1
def xor(L):
 x=0
 for a in L:x^=a
 return x
def dy(a,b,n=16):return sum(b<<(n*j) for j in bits(a))
def tens(a,b,c,n=16):return sum(c<<(n*j) for j in bits(dy(a,b,n)))
def kron(a,b):return dy(a,b,4)
def echelon(A):
 B={}
 for i,x in enumerate(A):
  v=1<<i
  while x:
   j=x.bit_length()-1
   if j not in B:B[j]=(x,v);break
   a,b=B[j];x^=a;v^=b
 return B
def reduce(B,x):
 y=0
 for j,(a,b) in sorted(B.items(),reverse=True):
  if x>>j&1:x^=a;y^=b
 return x,y
def seq(A,L):
 z=0
 for x in A:z|=1<<L.index(x)
 return z
def main(args):
 G0=[list(map(int,l.split())) for l in (P/'strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read_text().splitlines()]
 F=G0[:7];G=[list(zip(row[::3],row[1::3],row[2::3])) for row in G0[8:]]
 R=[list(map(int,l.split())) for l in (P/'strassen_nested_quota3_eight_rank2_incidence_m0.txt').read_text().splitlines()]
 D=json.loads((P/'strassen_nested_quota3_eight_coloop_summary.json').read_text())
 allowed=[i for i,f in enumerate(D['reps']) if not f[2] and f[3]==args.rank2]
 case_id=allowed[args.foot] if args.case is None else args.case
 assert case_id in allowed
 f=R[case_id];assert tuple(f[:7])==tuple(D['reps'][case_id][0])
 C0=[set(c for a,b,c in p) for p in G]
 options=[[g for g,q in enumerate(C0) if set(bits(x))<=q] for x in f[:7]]
 selected=[(e,p) for e in range(7) for p in bits(f[e])]
 assert len(selected)==9
 J=[]
 for e,p in selected:
  x=kron(F[e][2],p)
  if len(echelon(J+[x]))>len(J):J.append(x)
 assert len(J)==5
 H0=echelon(J)
 target={(e,p):reduce(H0,kron(F[e][2],p))[1] for e,p in selected}
 OB=echelon(dy(a,b,4) for a,b,c in F);assert len(OB)==7
 OX=[reduce(OB,1<<i) for i in range(16)]
 IB=[[reduce(B,1<<i) for i in range(16)] for B in [echelon(dy(a,b,4) for a,b,c in g) for g in G]]
 spanv=[xor(J[j] for j in bits(c)) for c in range(32)]
 if args.doubles==1: q=(1,1,2,3,4,5,6,7);tw=[3]
 else:q=(1,1,2,2,4,5,6,7);tw=[3,12]
 rr=tw[:]
 for u in range(1,256):
  if u.bit_count()!=3 or xor(q[i] for i in bits(u)):continue
  if len(echelon(rr+[u]))>len(rr):rr.append(u)
 assert len(rr)==5 and all(xor(q[i] for i in bits(u))==0 for u in rr)
 C=CNF(native=not args.proof)
 X=[[[C.new() for j in range(16)] for a in range(2)] for t in range(8)]
 Y=[[C.new() for j in range(5)] for t in range(5)]
 for p in X:
  for a in p:C.add(*a)
 # Sort by the numerical left mask, exactly the orientation used by the rank-two pair atlas.
 for b in tw:
  p,q=[X[t] for t in bits(b)];t=True
  for x,y in zip(reversed(p[0]),reversed(q[0])):
   C.add(C.NEG(t),C.NEG(x),y);t=C.AND(t,C.NEG(C.XOR(x,y)))
  C.add(C.NEG(t))
 if args.other_closed:
  A=json.loads(Path(args.other_closed).read_text())['orbits'][str(case_id)]
  assert A['footprint']==f[:7] and A[f'closed_d{3-args.doubles}']
 # Quotient-label flips forbid shared singleton factors; in the two-double case
 # they also forbid a common factor between a singleton and either doubled class.
 singleton_min=2 if args.doubles==1 else 4
 for i,j in combinations(range(8),2):
  if args.other_closed or i>=singleton_min or (args.doubles==2 and j>=singleton_min):
   for m in range(2):C.add(*[C.XOR(a,b) for a,b in zip(X[i][m],X[j][m])])
 DY=[[C.AND(t[0][j],t[1][k]) for j,k in product(range(16),repeat=2)] for t in X]
 if args.relaxed_cut:
  active=[]
  for t in DY:
   bits0=[]
   for a,b in product(range(4),repeat=2):
    def pix(j):
     u,v=divmod(j,4)
     return (4*a+u)*16+4*b+v
    for j in range(16):
     if j in OB:continue
     v=C.new()
     C.assert_parity([v]+[t[pix(k)] for k,(b,d) in enumerate(OX) if b>>j&1],False)
     bits0.append(v)
   f0=C.new()
   for v in bits0:C.add(C.NEG(v),f0)
   C.add(C.NEG(f0),*bits0)
   active.append(f0)
  C.add(C.tally(active,4))
 gauge=[[C.new() for t in Q] for Q in options]
 for Q in gauge:
  C.add(*Q)
  for a,b in combinations(Q,2):C.add(C.NEG(a),C.NEG(b))
 def lin(A,mask):
  return [A[i] for i in bits(mask)]
 def parity_gate(A,g):
  if not A:return
  q=C.new()
  C.assert_parity([*A,q],False)
  C.add(C.NEG(g),C.NEG(q))
 for i,u in enumerate(rr):
  R=[DY[j] for j in bits(u)]
  blk=[[None]*16 for e in F]
  for a,b in product(range(4),repeat=2):
   def pix(j):
    u,v=divmod(j,4)
    return (4*a+u)*16+4*b+v
   for j in range(16):
    if j in OB:continue
    V=[D0[pix(k)] for D0 in R for k,(b,d) in enumerate(OX) if b>>j&1]
    C.assert_parity(V,False)
   for e in range(7):
    v=C.new();blk[e][4*a+b]=v
    V=[D0[pix(k)] for D0 in R for k,(b,d) in enumerate(OX) if d>>e&1]
    C.assert_parity([*V,v],False)
  for e in range(7):
   K=blk[e]
   for g,t in zip(options[e],gauge[e]):
    B=IB[g]
    for j in range(16):
     V=[K[k] for k,(b,d) in enumerate(B) if b>>j&1]
     parity_gate(V,t)
    for p in bits(f[e]):
     j=next(j for j,(a,b,c) in enumerate(G[g]) if c==p)
     V=[K[k] for k,(b,d) in enumerate(B) if d>>j&1]
     parity_gate(V+lin(Y[i],target[e,p]),t)
 cube_seed=[]
 if args.pair_catalogue:
  records=None
  for line in Path(args.pair_catalogue).read_text().splitlines():
   tag,*row=line.split()
   row=list(map(int,row))
   if tag=='profile':
    if records is not None:break
    if row[:7]==f[:7]:records=[]
   elif records is not None:records.append(row)
  assert records is not None
  for i,t in enumerate(tw):
   r0,r1=map(X.__getitem__,bits(t))
   vv=[*r0[0],*r0[1],*r1[0],*r1[1],*Y[i]]
   weights=[]
   for a,b,c,d,la,*m in records:
    assert a<c and len(m) in (7,8)
    if args.marked_pair and i==0:
     assert len(m)==8
     if not m[7]:continue
    m=m[:7]
    z=C.new();weights.append(z)
    p=a+(b<<16)+(c<<32)+(d<<48)+(la<<64)
    for j,x in enumerate(vv):C.add(C.NEG(z),x if p>>j&1 else C.NEG(x))
    for j in range(7):
     C.add(C.NEG(z),*[x for g,x in zip(options[j],gauge[j]) if m[j]>>g&1])
   C.add(*weights)
   if i==0:cube_seed=weights
 # Every nonzero formal relation has nonzero incidence, and pair differences are rank-two corrections.
 for u in range(1,32):
  ps=[]
  for j in range(5):
   q=False
   for i in bits(u):q=C.XOR(q,Y[i][j])
   ps.append(q)
  C.add(*ps)
 for L in Y[:len(tw)]:
  for u in range(32):
   if not f[12]>>u&1:C.add(*[(x if not (u>>j&1) else C.NEG(x)) for j,x in enumerate(L)])
 stem=P/f'strassen_nested_quota3_eight_allgauge_fano_sat_geom{case_id}_d{args.doubles}{"_pairs" if args.pair_catalogue else ""}{"_relaxed" if args.relaxed_cut else ""}{"_marked" if args.marked_pair else ""}{"_otherclosed" if args.other_closed else ""}{"_cubes" if args.cube_seed else ""}'
 L=[' '.join(map(str,row+[0])) for row in C.clauses]
 L+=['x'+' '.join(map(str,([R[0] if z else -R[0]]+R[1:]+[0]))) for R,z in C.xors]
 file=stem.with_suffix('.cnf' if args.proof else '.xcnf');file.write_text(f'p cnf {C.n} {len(L)}\n'+'\n'.join(L)+'\n')
 print('geom',case_id,'foot',f[:7],'gauges',list(map(len,options)),'cnf',C.n,len(C.clauses),len(C.xors),flush=True)
 if args.cube_seed:
  assert cube_seed
  stem.with_suffix('.cubes').write_text('\n'.join(map(str,cube_seed))+'\n')
  if not args.external_model:return
 if args.external_model:
  rep=Path(args.external_model).read_text()
  assert 's SATISFIABLE' in rep
  val=True
 elif args.proof:
  from pysat.solvers import Cadical195
  with Cadical195(bootstrap_with=C.clauses,with_proof=True) as S:
   S.conf_budget(args.conflicts)
   val=S.solve_limited()
   if val is False:
    pr=S.get_proof();pf=stem.with_suffix('.drat')
    pf.write_text('\n'.join(pr)+'\n')
    checker=P.parent.parent/'rank48-public/proofs/drat-trim.run'
    verified=subprocess.run([str(checker),str(file),str(pf)],capture_output=True,encoding='utf-8')
    stem.with_suffix('.check.log').write_text(verified.stdout+verified.stderr)
    assert 's VERIFIED' in verified.stdout
   rep='s UNSATISFIABLE\n' if val is False else 's UNKNOWN\n' if val is None else 's SATISFIABLE\nv '+' '.join(map(str,S.get_model()))+' 0\n'
  stem.with_suffix('.proofsolver.log').write_text(rep)
 else:
  bin=[x for x in (P.parent.parent/'sat-local/cms/build').rglob('cryptominisat5') if x.is_file()];assert len(bin)==1
  try:
   run=subprocess.run([str(bin[0].resolve()),'--verb=0','--threads=1','--maxtime='+str(args.seconds),str(file)],capture_output=True,encoding='utf-8',timeout=args.seconds+20)
   rep=run.stdout+run.stderr
  except subprocess.TimeoutExpired as e:
   rep=(e.stdout.decode() if isinstance(e.stdout,bytes) else (e.stdout or ''))+'\ns UNKNOWN\n'
  stem.with_suffix('.log').write_text(rep)
  val=True if 's SATISFIABLE' in rep else False if 's UNSATISFIABLE' in rep else None
 out=None;sel=None
 if val:
  sol={int(x) for l in rep.splitlines() if l.startswith('v ') for x in l.split()[1:] if int(x)>0}
  E=[tuple(sum(1<<j for j,v in enumerate(a) if v in sol) for a in t) for t in X]
  B=[sum(1<<j for j,v in enumerate(q) if v in sol) for q in Y]
  B=echelon(B);assert len(B)==5
  cwords=[xor(rr[i] for i in bits(reduce(B,1<<j)[1])) for j in range(5)]
  E=[(*s,xor(J[j] for j,t in enumerate(cwords) if t>>i&1)) for i,s in enumerate(E)]
  assert all(all(x) for x in E)
  sel=[next(q for q,v in zip(opt,w) if v in sol) for opt,w in zip(options,gauge)]
  D0=[(kron(A,a),kron(B,b),kron(C,c)) for e,(A,B,C) in enumerate(F) for a,b,c in G[sel[e]]]
  T=[7*e+j for e,g in enumerate(sel) for j,(_,_,c) in enumerate(G[g]) if f[e]>>c&1]
  assert len(T)==9
  P0=echelon(dy(a,b) for a,b,c in D0);assert len(P0)==49
  corrections=[0]*49
  for a,b,c in E:
   _,w=reduce(P0,dy(a,b))
   for j in bits(w):corrections[j]^=c
  allterms=E+[(a,b,c^corrections[j]) for j,(a,b,c) in enumerate(D0) if c^corrections[j]]
  assert len(allterms)<=48 and not any(D0[j][2]^corrections[j] for j in T)
  assert xor(tens(*t) for t in allterms)==xor(tens(*t) for t in D0)
  out=allterms
 stem.with_suffix('.proof.json' if args.proof else '.json').write_text(json.dumps({'geom':case_id,'gauges':sel,'foot':f[:7],'sat':val,'doubles':args.doubles,'drat_verified':args.proof and val is False,'terms_mod2':out},separators=(',',':'))+'\n')
 print('exact status',val,flush=True)
if __name__=='__main__':
 p=argparse.ArgumentParser()
 p.add_argument('--case',type=int);p.add_argument('--pair-catalogue');p.add_argument('--cube-seed',action='store_true');p.add_argument('--external-model');p.add_argument('--other-closed');p.add_argument('--marked-pair',action='store_true');p.add_argument('--relaxed-cut',action='store_true');p.add_argument('--proof',action='store_true');p.add_argument('--conflicts',type=int,default=3000000);p.add_argument('--doubles',type=int,choices=(1,2),default=1);p.add_argument('--foot',type=int,default=0);p.add_argument('--rank2',type=int,default=1);p.add_argument('--gauge',type=int,default=0);p.add_argument('--seconds',type=int,default=80)
 main(p.parse_args())
