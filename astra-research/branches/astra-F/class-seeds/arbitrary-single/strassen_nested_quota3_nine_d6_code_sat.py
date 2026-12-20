#!/usr/bin/env python3
"""Exact nine-exterior binary completion, full coefficient rank, all compatible independent gauges."""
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
 case_id=args.case;code_id=args.code
 D=json.loads((P/'strassen_nested_quota3_nine_d6_reduced_geometry_m0.json').read_text())
 f,weight,rectangle,shape=D['orbits'][case_id]
 assert rectangle<8
 L=json.loads((P/'strassen_nested_quota3_nine_d6_rank3_outer_incidence_bound.json').read_text())
 U0={tuple(a):m for a,n,m in L['orbits']};mask3=U0[tuple(f)]
 L={tuple(x[:7]):x for x in [list(map(int,l.split())) for l in (P/'strassen_nested_quota3_nine_d6_rank2_incidence_m0.txt').read_text().splitlines()]}
 mask2=L[tuple(f)][12]
 codes=json.loads((P/'strassen_nested_quota3_nine_full_codes.json').read_text())['orbits']
 chart=codes[code_id]
 C0=[set(c for a,b,c in p) for p in G]
 options=[[g for g,q in enumerate(C0) if set(bits(x))<=q] for x in f[:7]]
 selected=[(e,p) for e in range(7) for p in bits(f[e])]
 assert len(selected)==10
 J=[]
 for e,p in selected:
  x=kron(F[e][2],p)
  if len(echelon(J+[x]))>len(J):J.append(x)
 assert len(J)==6
 H0=echelon(J)
 target={(e,p):reduce(H0,kron(F[e][2],p))[1] for e,p in selected}
 OB=echelon(dy(a,b,4) for a,b,c in F);assert len(OB)==7
 OX=[reduce(OB,1<<i) for i in range(16)]
 IB=[[reduce(B,1<<i) for i in range(16)] for B in [echelon(dy(a,b,4) for a,b,c in g) for g in G]]
 spanv=[xor(J[j] for j in bits(c)) for c in range(64)]
 rr=chart['formal_image_basis']
 BR=echelon(rr)
 assert len(rr)==6 and all(any(u>>j&1 for u in rr) for j in range(9))
 allrelations=rr
 C=CNF(native=not args.proof)
 X=[[[C.new() for j in range(16)] for a in range(2)] for t in range(9)]
 Y=[[C.new() for j in range(6)] for t in range(6)]
 for p in X:
  for a in p:C.add(*a)
 if args.flipcuts:
  T=json.loads((P/'strassen_nested_quota3_nine_d6_flip_cuts_m0.json').read_text())['cuts']
  for i,j in T.get(str(case_id),{}).get(str(code_id),[]):
   for a in range(2):C.add(*[C.XOR(x,y) for x,y in zip(X[i][a],X[j][a])])
 if args.core:
  assert (case_id,code_id) in {(u,v) for u,v,w in json.loads((P/'strassen_nested_quota3_nine_d6_triple_core_live_m0.json').read_text())['cells']}
  for i,j in combinations(range(9),2):
   for a in range(2):C.add(*[C.XOR(x,y) for x,y in zip(X[i][a],X[j][a])])
 if args.norelaxedzero:
  ext=[]
  for t in X:
   absent=True
   for a,b,c in F:
    yes=True
    for A,x in zip(t,(a,b),strict=True):
     j0=next(bits(x))
     for i in range(4):
      if i==j0:continue
      for j in range(4):
       v0=A[4*i+j]
       test=C.NEG(C.XOR(v0,A[4*j0+j])) if x>>i&1 else C.NEG(v0)
       yes=C.AND(yes,test)
    absent=C.AND(absent,C.NEG(yes))
   ext.append(absent)
  C.add(*ext)
 # Permutations of equal augmented columns preserve the two fixed codes.
 for i,j in combinations(range(9),2):
  if chart['quotient'][i]!=chart['quotient'][j]:continue
  for a in range(2):C.add(*[C.XOR(x,y) for x,y in zip(X[i][a],X[j][a])])
  t=True
  for x,y in zip(sum(X[i],[]),sum(X[j],[])):
   C.add(C.NEG(t),C.NEG(x),y);t=C.AND(t,C.NEG(C.XOR(x,y)))
  C.add(C.NEG(t))
 eval0=[sum(((u&v).bit_count()%2)<<j for j,u in enumerate(target[s] for s in selected)) for v in range(64)]
 assert len(set(eval0))==64 and all(y.bit_count()!=1 for y in eval0)
 DY=[[C.AND(t[0][j],t[1][k]) for j,k in product(range(16),repeat=2)] for t in X]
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
 for i,u in enumerate(allrelations):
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
 def vword(u,j):
  q=False;rem,t=reduce(BR,u);assert not rem
  for i in bits(t):q=C.XOR(q,Y[i][j])
  return q
 for u in range(1,64):
  ps=[]
  for j in range(6):
   q=False
   for i in bits(u):q=C.XOR(q,Y[i][j])
   ps.append(q)
  C.add(*ps)
 for name,mask in [('weight2',mask2),('weight3',mask3)]:
  for u in chart[name]:
   L0=[vword(u,j) for j in range(6)]
   for p0 in range(64):
    if not mask>>p0&1:C.add(*[C.NEG(v) if p0>>j&1 else v for j,v in enumerate(L0)])

 if args.linecuts:
  byfoot={};key=None
  for line0 in (P/'strassen_nested_quota3_nine_d6_gauge_export_m0.txt').read_text().splitlines():
   tag,*body=line0.split();body=list(map(int,body))
   if tag=='geometry':key=tuple(body[:7]);byfoot[key]=[]
   elif tag=='line':byfoot[key].append((body[:3],body[3:]))
  for c0 in sorted(set(chart['quotient'])):
   T=[i for i,q in enumerate(chart['quotient']) if q==c0]
   if len(T)!=3:continue
   u=(1<<T[0])|(1<<T[1]);v=(1<<T[0])|(1<<T[2]);sel=[]
   yu=[vword(u,j) for j in range(6)];yv=[vword(v,j) for j in range(6)]
   for V,M in byfoot[tuple(f)]:
    for s0,t0 in product(V,repeat=2):
     if s0==t0:continue
     allow=[[t for g,t in zip(Q,K) if M[i]>>g&1] for i,(Q,K) in enumerate(zip(options,gauge))]
     if not all(allow):continue
     s=C.new();sel.append(s)
     for y,z in [(yu,s0),(yv,t0)]:
      for j,w0 in enumerate(y):C.add(C.NEG(s),w0 if z>>j&1 else C.NEG(w0))
     for u0 in allow:C.add(C.NEG(s),*u0)
   C.add(*sel)
 stem=P/f'strassen_nested_quota3_nine_d6_code_sat_g{case_id}_c{code_id}'
 if args.norelaxedzero:stem=stem.with_name(stem.name+"_nr0")
 if args.flipcuts:stem=stem.with_name(stem.name+"_flip")
 if args.core:stem=stem.with_name(stem.name+"_core")
 if args.linecuts:stem=stem.with_name(stem.name+"_line")

 L=[' '.join(map(str,row+[0])) for row in C.clauses]
 L+=['x'+' '.join(map(str,([R[0] if z else -R[0]]+R[1:]+[0]))) for R,z in C.xors]
 file=stem.with_suffix('.cnf' if args.proof else '.xcnf');file.write_text(f'p cnf {C.n} {len(L)}\n'+'\n'.join(L)+'\n')
 print('geom',case_id,'foot',f[:7],'gauges',list(map(len,options)),'cnf',C.n,len(C.clauses),len(C.xors),flush=True)
 if args.proof:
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
  B=echelon(B);assert len(B)==6
  cwords=[xor(rr[i] for i in bits(reduce(B,1<<j)[1])) for j in range(6)]
  E=[(*s,xor(J[j] for j,t in enumerate(cwords) if t>>i&1)) for i,s in enumerate(E)]
  assert all(all(x) for x in E)
  sel=[next(q for q,v in zip(opt,w) if v in sol) for opt,w in zip(options,gauge)]
  D0=[(kron(A,a),kron(B,b),kron(C,c)) for e,(A,B,C) in enumerate(F) for a,b,c in G[sel[e]]]
  T=[7*e+j for e,g in enumerate(sel) for j,(_,_,c) in enumerate(G[g]) if f[e]>>c&1]
  assert len(T)==10
  P0=echelon(dy(a,b) for a,b,c in D0);assert len(P0)==49
  corrections=[0]*49
  for a,b,c in E:
   _,w=reduce(P0,dy(a,b))
   for j in bits(w):corrections[j]^=c
  allterms=E+[(a,b,c^corrections[j]) for j,(a,b,c) in enumerate(D0) if c^corrections[j]]
  assert len(allterms)<=48 and not any(D0[j][2]^corrections[j] for j in T)
  assert xor(tens(*t) for t in allterms)==xor(tens(*t) for t in D0)
  out=allterms
 stem.with_suffix('.proof.json' if args.proof else '.json').write_text(json.dumps({'geom':case_id,'gauges':sel,'foot':f[:7],'sat':val,'code':code_id,'drat_verified':args.proof and val is False,'terms_mod2':out},separators=(',',':'))+'\n')
 print('exact status',val,flush=True)
if __name__=='__main__':
 p=argparse.ArgumentParser()
 p.add_argument('--case',type=int,required=True);p.add_argument('--code',type=int,required=True)
 p.add_argument('--linecuts',action='store_true');p.add_argument('--core',action='store_true');p.add_argument('--norelaxedzero',action='store_true');p.add_argument('--flipcuts',action='store_true');p.add_argument('--proof',action='store_true');p.add_argument('--conflicts',type=int,default=3000000);p.add_argument('--seconds',type=int,default=90)
 main(p.parse_args())
