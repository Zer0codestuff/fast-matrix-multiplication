#!/usr/bin/env python3
"""Exact nine-exterior binary completion, full coefficient rank, all compatible independent gauges."""
import argparse,json,sys,subprocess
from itertools import product,combinations
from pathlib import Path
from pair49_n13_deep_exact_sat import CNF
from finite_membership_bdd import encode as bdd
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
 mask4=None
 if args.linebounds:
  line={int(i):(int(a),int(b)) for i,w,a,b in (l.split() for l in (P/'strassen_nested_quota4_nine_line_rank_bounds_m0.txt').open())}
  A4={tuple(f):m for f,n,m in json.loads((P/'strassen_nested_quota3_nine_d5_rank4_outer_incidence_bound.json').read_text())['orbits']}
  mask3&=line[case_id][0];mask4=A4[tuple(f)]&line[case_id][1]

 L={tuple(x[:7]):x for x in [list(map(int,l.split())) for l in (P/'strassen_nested_quota3_nine_d5_rank2_incidence_m0.txt').read_text().splitlines()]}
 mask2=L[tuple(f)][12]
 codes=json.loads((P/'strassen_nested_quota4_nine_full_codes.json').read_text())['orbits']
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
 assert len(rr)==5
 allrelations=rr
 C=CNF(native=not args.proof)
 X=[[[C.new() for j in range(16)] for a in range(2)] for t in range(9)]
 Y=[[C.new() for j in range(5)] for t in range(5)]
 for p in X:
  for a in p:C.add(*a)
 if args.flipcuts or args.tiledflips:
  T=json.loads((P/(args.flipledger or ('strassen_nested_quota4_nine_tiled_live_m0.json' if args.tiledflips else 'strassen_nested_quota4_nine_flip_cuts_m0.json'))).read_text())['cuts']
  for i,j in T.get(str(case_id),{}).get(str(code_id),[]):
   for a in range(2):C.add(*[C.XOR(x,y) for x,y in zip(X[i][a],X[j][a])])
 if args.norelaxedzero or args.nonzerostar:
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
  if args.nonzerostar:
   assert code_id==17 and all(u&1 for u in chart['weight3'])
   C.add(ext[0])
 # Permutations of equal augmented columns preserve the two fixed codes.
 for i,j in combinations(range(9),2):
  if chart['quotient'][i]!=chart['quotient'][j]:continue
  t=True
  for x,y in zip(sum(X[i],[]),sum(X[j],[])):
   C.add(C.NEG(t),C.NEG(x),y);t=C.AND(t,C.NEG(C.XOR(x,y)))
  C.add(C.NEG(t))
 eval0=[sum(((u&v).bit_count()%2)<<j for j,u in enumerate(target[s] for s in selected)) for v in range(32)]
 assert len(set(eval0))==32 and all(y.bit_count()!=1 for y in eval0)
 DY=[[C.AND(t[0][j],t[1][k]) for j,k in product(range(16),repeat=2)] for t in X]
 if args.capdirection:
  caps=json.loads((P/'strassen_nested_quota4_nine_cap_only_rectangular_m0.json').read_text())
  assert code_id==13 and str(case_id) in caps
  for i,j in combinations(range(9),2):
   for h in range(2):C.add(*[C.XOR(x,y) for x,y in zip(X[i][h],X[j][h])])
  rep={v:chart['quotient'].index(v) for v in set(chart['quotient'])}
  dif={}
  for a,b in combinations(sorted(rep),2):dif.setdefault(a^b,(rep[a],rep[b]))
  assert len(dif)==7
  zeros=[]
  for i,j in dif.values():
   t=True
   for a,b in product(range(4),repeat=2):
    def pix(k):
     u,v=divmod(k,4)
     return (4*a+u)*16+4*b+v
    for k in range(16):
     if k in OB:continue
     q0=False
     for z in (i,j):
      for s,(u,d) in enumerate(OX):
       if u>>k&1:q0=C.XOR(q0,DY[z][pix(s)])
     t=C.AND(t,C.NEG(q0))
   zeros.append(t)
  if args.capinjective:
   for a in zeros:C.add(C.NEG(a))
  else:
   for a,b in combinations(zeros,2):C.add(C.NEG(a),C.NEG(b))
 gauge=[[C.new() for t in Q] for Q in options]
 for Q in gauge:
  C.add(*Q)
  for a,b in combinations(Q,2):C.add(C.NEG(a),C.NEG(b))
 if args.gaugefix:
  E=[e for e,u in enumerate(f) if u.bit_count()>=2];assert len(E)==3
  for e,h in zip(E,args.gaugefix,strict=True):C.add(gauge[e][options[e].index(h)])
 pinned_masks=None;pidref=None
 if args.capanchor:
  assert args.capdirection
  dup=[(i,j) for i,j in combinations(range(9),2) if chart['quotient'][i]==chart['quotient'][j]]
  assert len(dup)==1
  ia,ib=dup[0];selectors=[]
  def lsb(A):return tuple(t>>h&1 for t in A for h in range(16))
  for i0,la,lb,ra,rb,trace,*masks in (list(map(int,l.split())) for l in (P/'strassen_nested_quota4_nine_cap_anchors_m0.txt').open()):
   if i0!=case_id:continue
   if args.anchorindex is not None and args.anchorindex!=len(selectors):selectors.append(False);continue
   if args.anchorindex is not None:pinned_masks=masks
   tr=(la,lb);ts=(ra,rb)
   if lsb(tr)>lsb(ts):
    tr,ts=ts,tr
    if args.anchorindex is not None:pidref=ib
   elif args.anchorindex is not None:pidref=ia
   q=True if args.anchorindex is not None else C.new();selectors.append(q)
   for endpoint,W0 in ((ia,tr),(ib,ts)):
    for h in range(2):
     for y,x in enumerate(X[endpoint][h]):C.add(C.NEG(q),x if W0[h]>>y&1 else C.NEG(x))
   for e,(Q,ids,M) in enumerate(zip(gauge,options,masks,strict=True)):
    if len(Q)!=sum(bool(M>>g&1) for g in ids):C.add(C.NEG(q),*[z for z,g in zip(Q,ids,strict=True) if M>>g&1])
  assert selectors
  C.add(*selectors)
 table=[]
 if args.bdd:
  for e in range(7):
   t=list(bits(f[e]));bb=set()
   for g in options[e]:
    if pinned_masks is not None and not(pinned_masks[e]>>g&1):continue
    d={c:j for j,(a,b,c) in enumerate(G[g])}
    X0=[dy(a,b,4) for a,b,c in G[g]]
    for u in range(128):
     native=xor(X0[j] for j in bits(u));w=sum(((u>>d[c])&1)<<j for j,c in enumerate(t))
     bb.add(native|(w<<16))
   assert bb;table.append((t,bb))
 def lin(A,mask):
  return [A[i] for i in bits(mask)]
 def parity_gate(A,g):
  if not A:return
  q=C.new()
  C.assert_parity([*A,q],False)
  C.add(C.NEG(g),C.NEG(q))
 Blocks=[]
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
  Blocks.append(blk)
  for e in range(7):
   K=blk[e]
   if args.bdd:
    t,bb=table[e];loc=[]
    for p in t:
     q=False
     for v in lin(Y[i],target[e,p]):q=C.XOR(q,v)
     loc.append(q)
    C.add(bdd(C,K+loc,bb))
   for g,t in zip(options[e],gauge[e]):
    B=IB[g]
    for j in range(16):
     V=[K[k] for k,(b,d) in enumerate(B) if b>>j&1]
     parity_gate(V,t)
    for p in bits(f[e]):
     j=next(j for j,(a,b,c) in enumerate(G[g]) if c==p)
     V=[K[k] for k,(b,d) in enumerate(B) if d>>j&1]
     parity_gate(V+lin(Y[i],target[e,p]),t)
 VW={}
 def vword(u,j):
  if (u,j) not in VW:
   q=False;rem,t=reduce(BR,u);assert not rem
   for i in bits(t):q=C.XOR(q,Y[i][j])
   VW[u,j]=q
  return VW[u,j]
 for u in range(1,32):
  ps=[]
  for j in range(5):
   q=False
   for i in bits(u):q=C.XOR(q,Y[i][j])
   ps.append(q)
  C.add(*ps)
 if mask4 is not None:
  chart['weight4']=[t for t in range(512) if t.bit_count()==4 and not xor(chart['quotient'][j] for j in bits(t))]
 BOUND=[('weight2',mask2),('weight3',mask3)]+([('weight4',mask4)] if mask4 is not None else [])
 for name,mask in BOUND:
  for u in chart[name]:
   L0=[vword(u,j) for j in range(5)]
   for p0 in range(32):
    if not mask>>p0&1:C.add(*[C.NEG(v) if p0>>j&1 else v for j,v in enumerate(L0)])
 if args.omissionexact or args.rectangle89:
  # F141: no additional native cancellation. F158: if completing the
  # missing rectangle coefficient by killing an exterior is possible,
  # the resulting <=8-exterior rank-48 contradicts F100.
  E=[e for e,u in enumerate(f) if u.bit_count()>=2];assert len(E)==3
  common=0
  for e in E:common|=f[e]
  special=None;orth=None
  if args.rectangle89:
   assert common.bit_count()==3 and sum(f[e].bit_count() for e in E)==8
   assert not xor(F[e][2] for e in E) and not xor(bits(common))
   sh=[(e,p) for e in E for p in bits(common) if f[e]>>p&1];assert len(sh)==8
   e,p=next((e,p) for e in E for p in bits(common) if not(f[e]>>p&1));special=(e,p)
   Z=[reduce(H0,kron(F[e][2],p))[1] for e,p in sh];assert len(echelon(Z))==4
   O=[v for v in range(1,32) if all(not((v&z).bit_count()%2) for z in Z)];assert len(O)==1;orth=O[0]
   W={}
   for v in range(1,32):
    z=xor(rr[j] for j in bits(v));u=True
    for k in range(5):
     q=vword(z,k);u=C.AND(u,q if orth>>k&1 else C.NEG(q))
    W[v]=u
  for e in range(7):
   for g,gs in zip(options[e],gauge[e]):
    for t,(a,b,p) in enumerate(G[g]):
     if f[e]>>p&1:continue
     off,cp=reduce(H0,kron(F[e][2],p))
     if off:continue
     d=[]
     for i in range(5):
      q=False
      for s,(_,cc) in enumerate(IB[g]):
       if cc>>t&1:q=C.XOR(q,Blocks[i][e][s])
      for v in lin(Y[i],cp):q=C.XOR(q,v)
      d.append(q)
     C.add(C.NEG(gs),*d)
     if (e,p)==special:
      for j in range(9):
       h=sum((a>>j&1)<<i for i,a in enumerate(rr));assert h
       nogood=[C.NEG(x) if h>>i&1 else x for i,x in enumerate(d)]
       for v in range(1,32):
        if (v&h).bit_count()%2:C.add(C.NEG(gs),C.NEG(W[v]),*nogood)
 if args.linegauges:
  assert args.linebounds
  EQ={}
  G0=[dict(zip(a,b)) for a,b in zip(options,gauge)]
  for l in (P/'strassen_nested_quota4_nine_line_gauge_bounds_full_m0.txt').open():
   g,r,p0,a,x,b,y,c,z=map(int,l.split())
   if g!=case_id or not ((mask3 if r==3 else mask4)>>p0&1):continue
   if x not in G0[a] or y not in G0[b] or z not in G0[c]:continue
   forbid=[C.NEG(G0[a][x]),C.NEG(G0[b][y]),C.NEG(G0[c][z])]
   for u in chart[f'weight{r}']:
    key=(u,p0)
    if key not in EQ:
     row=[vword(u,j) for j in range(5)];t=True
     for j,v in enumerate(row):t=C.AND(t,v if p0>>j&1 else C.NEG(v))
     EQ[key]=t
    C.add(C.NEG(EQ[key]),*forbid)
 if args.outerprojection:
  assert args.anchorindex is not None and args.capinjective and pidref is not None
  leafs=tuple(e for e,v in enumerate(f) if v);assert len(leafs)==3
  unselected=next(t for t,x in enumerate(chart['quotient']) if t!=pidref and x==chart['quotient'][pidref]);G0=[dict(zip(a,b)) for a,b in zip(options,gauge)]
  U4=[u for u in range(512) if u.bit_count()==4 and u>>pidref&1 and not(u>>unselected&1) and not xor(chart['quotient'][j] for j in bits(u))]
  assert len(U4)==7
  W0={(a,b,c):kept for i,j,a,b,c,full,kept in (map(int,l.split()) for l in (P/'strassen_nested_quota4_nine_cap_pinned_outer_projection_m0.txt').open()) if i==case_id and j==args.anchorindex}
  assert set(W0)==set(product(*([q for q in options[e] if pinned_masks[e]>>q&1] for e in leafs)))
  wmask=0
  for W0a in W0.values():wmask|=W0a
  for u in U4:
   for v in range(32):
    if not(wmask>>v&1):C.add(*[C.NEG(vword(u,j)) if v>>j&1 else vword(u,j) for j in range(5)])
  for gg,kept in W0.items():
   forbid=[C.NEG(G0[e][g]) for e,g in zip(leafs,gg,strict=True)]
   for u in U4:
    for v in bits(wmask&~kept):
     C.add(*forbid,*[C.NEG(vword(u,j)) if v>>j&1 else vword(u,j) for j in range(5)])
 if args.jointtriangle:
  assert code_id>=14
  stem0=args.jointtriangle
  opts={(a,b,c) for i,a,b,c,k,q in (map(int,l.split()) for l in (P/f'{stem0}_embeddings_full_m0.txt').open()) if i==case_id and k==code_id and q}
  loc=[(e,p) for e,p in enumerate(f) if p.bit_count()>=2];assert len(loc)==3
  E=[e for e,p in loc];G0=[dict(zip(a,b)) for a,b in zip(options,gauge)]
  PA={tuple(t[1:4]):t[4:] for l in (P/f'{stem0}_full_m0.txt').open() if (t:=list(map(int,l.split())))[0]==case_id}
  Pairs=[(a,b) for a,b in combinations(chart['weight3'],2) if (a&b).bit_count()==1]
  assert Pairs
  for g in product(*(options[e] for e in E)):
   if g not in opts:C.add(*(C.NEG(G0[e][j]) for e,j in zip(E,g,strict=True)))
  EQ={}
  def EV(u,x):
   t=(u,x)
   if t not in EQ:
    q=True
    for j in range(5):
     z=vword(u,j);q=C.AND(q,z if x>>j&1 else C.NEG(z))
    EQ[t]=q
   return EQ[t]
  for g in opts:
   t=[C.NEG(G0[e][j]) for e,j in zip(E,g,strict=True)]
   for h in PA[g]:
    x,y=divmod(h,32)
    for a,b in Pairs:
     C.add(*t,C.NEG(EV(a,x)),C.NEG(EV(b,y)))
     C.add(*t,C.NEG(EV(a,y)),C.NEG(EV(b,x)))
 if args.fullnetwork:
  assert code_id in (16,17) and (code_id==16 or args.canonicalnetwork)
  sfx='_even_canonical' if args.evencanon17 else '_canonical' if args.canonicalnetwork else ''
  assert not args.evencanon17 or code_id==17
  source=P/(args.networkmap or f'strassen_nested_quota4_nine_code{code_id}_network_gauge_maps{sfx}_m0.json')
  JN={(a,b,c):V for i,a,b,c,V in json.loads(source.read_text()) if i==case_id}
  E=[e for e,u in enumerate(f) if u.bit_count()>=2];assert len(E)==3
  G0=[dict(zip(a,b)) for a,b in zip(options,gauge)]
  Ex={};
  for W0 in product(*(options[e] for e in E)):
   Z=[C.NEG(G0[e][g]) for e,g in zip(E,W0,strict=True)]
   if W0 not in JN:C.add(*Z);continue
   v=tuple(JN[W0]);h=Ex.get(v)
   if h is None:h=bdd(C,[x for r in Y[:(4 if code_id==17 and not args.evencanon17 else 5)] for x in r],v);Ex[v]=h
   C.add(*Z,h)
  print('physical-gauge covariances',len(JN),'eligible full maps',sum(map(len,JN.values())),'distinct domains',len(Ex),flush=True)
 stem=P/f'strassen_nested_quota4_nine_code_sat_g{case_id}_c{code_id}'
 if args.capdirection:stem=stem.with_name(stem.name+("_capinjective" if args.capinjective else "_capdir"))
 if args.norelaxedzero:stem=stem.with_name(stem.name+"_nr0")
 if args.nonzerostar:stem=stem.with_name(stem.name+"_nonzerostar")
 if args.gaugefix:stem=stem.with_name(stem.name+"_fixed"+"x".join(map(str,args.gaugefix)))
 if args.omissionexact:stem=stem.with_name(stem.name+"_omissions")
 if args.rectangle89:stem=stem.with_name(stem.name+"_rectangle89")
 if args.outerprojection:stem=stem.with_name(stem.name+"_projection")
 if args.bdd:stem=stem.with_name(stem.name+"_bdd")
 if args.jointtriangle:stem=stem.with_name(stem.name+"_joint")
 if args.fullnetwork:stem=stem.with_name(stem.name+"_fullnetwork"+("_even_canonical" if args.evencanon17 else "_canonical" if args.canonicalnetwork else ""))
 if args.tiledflips:stem=stem.with_name(stem.name+"_tileflips")
 if args.flipcuts:stem=stem.with_name(stem.name+"_flip")
 if args.capanchor:stem=stem.with_name(stem.name+"_anchor"+("all" if args.anchorindex is None else str(args.anchorindex)))
 if args.linebounds:stem=stem.with_name(stem.name+"_r4line")
 if args.linegauges:stem=stem.with_name(stem.name+"_gauge")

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
 p.add_argument('--fullnetwork',action='store_true');p.add_argument('--canonicalnetwork',action='store_true');p.add_argument('--evencanon17',action='store_true');p.add_argument('--networkmap');p.add_argument('--gaugefix',type=int,nargs=3);p.add_argument('--jointtriangle');p.add_argument('--tiledflips',action='store_true');p.add_argument('--flipledger');p.add_argument('--outerprojection',action='store_true');p.add_argument('--bdd',action='store_true');p.add_argument('--capanchor',action='store_true');p.add_argument('--anchorindex',type=int);p.add_argument('--capinjective',action='store_true');p.add_argument('--capdirection',action='store_true');p.add_argument('--linegauges',action='store_true');p.add_argument('--linebounds',action='store_true');p.add_argument('--norelaxedzero',action='store_true');p.add_argument('--nonzerostar',action='store_true');p.add_argument('--omissionexact',action='store_true');p.add_argument('--rectangle89',action='store_true');p.add_argument('--flipcuts',action='store_true');p.add_argument('--proof',action='store_true');p.add_argument('--conflicts',type=int,default=3000000);p.add_argument('--seconds',type=int,default=90)
 args=p.parse_args();args.capdirection|=args.capinjective or args.capanchor;main(args)
