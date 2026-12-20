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
 case_id=args.case;code_id=args.code
 D=json.loads((P/'strassen_nested_quota3_nine_d5_geometry_m0.json').read_text())
 f,weight,rectangle,shape=D['orbits'][case_id]
 assert rectangle<9
 L=json.loads((P/'strassen_nested_quota3_nine_d5_rank3_outer_incidence_bound.json').read_text())
 U0={tuple(a):m for a,n,m in L['orbits']};mask3=U0[tuple(f)]
 L={tuple(x[:7]):x for x in [list(map(int,l.split())) for l in (P/'strassen_nested_quota3_nine_d5_rank2_incidence_m0.txt').read_text().splitlines()]}
 assert L[tuple(f)][12].bit_count()==1
 ell=L[tuple(f)][12].bit_length()-1
 codes=json.loads((P/'strassen_nested_quota3_nine_deficient_codes.json').read_text())['orbits']
 chart=codes[code_id]
 C0=[set(c for a,b,c in p) for p in G]
 options=[[g for g,q in enumerate(C0) if set(bits(x))<=q] for x in f[:7]]
 selected=[(e,p) for e in range(7) for p in bits(f[e])]
 assert len(selected)==10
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
 rr=chart['formal_image_basis']
 BR=echelon(rr)
 K=[u for u in range(1,512) if not xor(chart['quotient'][j] for j in bits(u))]
 ext=min((u for u in K if reduce(BR,u)[0]),key=lambda u:(u.bit_count(),u))
 assert ext.bit_count()==2 and len(rr)==5
 allrelations=[*rr,ext]
 C=CNF(native=not args.proof)
 X=[[[C.new() for j in range(16)] for a in range(2)] for t in range(9)]
 Y=[[C.new() for j in range(5)] for t in range(5)]
 for p in X:
  for a in p:C.add(*a)
 # Permutations of equal augmented columns preserve the two fixed codes.
 for i,j in combinations(range(9),2):
  if chart['parity'][i]!=chart['parity'][j]:continue
  t=True
  for x,y in zip(sum(X[i],[]),sum(X[j],[])):
   C.add(C.NEG(t),C.NEG(x),y);t=C.AND(t,C.NEG(C.XOR(x,y)))
  C.add(C.NEG(t))
 RW=[C.new() for e in selected]
 byslot={s:i for i,s in enumerate(selected)}
 eval0=[sum(((u&v).bit_count()%2)<<j for j,u in enumerate(target[s] for s in selected)) for v in range(32)]
 bad=set(eval0)
 for j in range(10):bad.update(u^(1<<j) for u in eval0)
 for u in bad:C.add(*[(C.NEG(v) if u>>j&1 else v) for j,v in enumerate(RW)])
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
     parity_gate(V+(lin(Y[i],target[e,p]) if i<5 else [RW[byslot[e,p]]]),t)
 def vword(u,j):
  q=False;rem,t=reduce(BR,u);assert not rem
  for i in bits(t):q=C.XOR(q,Y[i][j])
  return q
 for u in range(1,32):
  ps=[]
  for j in range(5):
   q=False
   for i in bits(u):q=C.XOR(q,Y[i][j])
   ps.append(q)
  C.add(*ps)
 for u in chart['weight2']:
  for j in range(5):C.add(vword(u,j) if ell>>j&1 else C.NEG(vword(u,j)))
 for u in chart['weight3']:
  L0=[vword(u,j) for j in range(5)]
  for p0 in range(32):
   if not mask3>>p0&1:C.add(*[C.NEG(v) if p0>>j&1 else v for j,v in enumerate(L0)])
 stem=P/f'strassen_nested_quota3_nine_d5_code_sat_g{case_id}_c{code_id}'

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
  B=echelon(B);assert len(B)==5
  cwords=[xor(rr[i] for i in bits(reduce(B,1<<j)[1])) for j in range(5)]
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
 p.add_argument('--proof',action='store_true');p.add_argument('--conflicts',type=int,default=3000000);p.add_argument('--seconds',type=int,default=90)
 main(p.parse_args())
