#!/usr/bin/env python3
"""Exact ten-exterior rank-five virtual chart, optional literal triangle/covariance and pencil cuts."""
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
 N='strassen_nested_quota5_ten_d5_s11'
 f,weight,rectangle=json.load(open('strassen_nested_quota3_ten_d5_geometry_m0.json'))[case_id]
 CODE=[list(map(int,l.split())) for l in open('strassen_nested_quota5_ten_complete_codes_m0.txt').read().splitlines()[1:]]
 v=CODE[code_id];assert v[0]==code_id
 n2,n3,n4=v[4:7];cl=v[7:17];rr=v[17:22];lo=v[22:]
 chart={'quotient':cl,'weight2':lo[:n2],'weight3':lo[n2:n2+n3],'weight4':lo[n2+n3:]}
 A0=json.load(open(N+'_joint_gauge_embeddings_m0.map.json'))
 a=list(filter(lambda r:r[0]==case_id,A0));assert len(a)==1
 mask2,mask3,mask4=a[0][3:6]
 C0=[set(c for a,b,c in p) for p in G]
 options=[[g for g,q in enumerate(C0) if set(bits(x))<=q] for x in f]
 # Common physical inner output-stabilizer, fixing all covariances.
 Inst=[tuple(sorted(g)) for g in G];at={v:i for i,v in enumerate(Inst)}
 def lin0(a,x):return xor(a[j] for j in bits(x))
 K=[list(map(int,l.split())) for l in open('strassen_nested_inner_output_kernel_m0.in').read().splitlines()[1:]]
 perms=[[at[tuple(sorted((lin0(k[:4],x),lin0(k[4:],y),z) for x,y,z in B))] for B in G] for k in K]
 options[0]=[u for u in options[0] if u==min(p[u] for p in perms)]
 selected=[(e,p) for e in range(7) for p in bits(f[e])]
 assert len(selected)==11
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
 BR=echelon(rr);assert len(BR)==5
 allrelations=rr
 C=CNF(native=not args.proof)
 X=[[[C.new() for j in range(16)] for a in range(2)] for t in range(10)]
 Y=[[C.new() for j in range(5)] for t in range(5)]
 for p in X:
  for a in p:C.add(*a)
 if args.flip or args.minimum:
  D=json.load(open(N+'_flip_cuts_m0.json'))[str(case_id)][str(code_id)]
  for i,j,x,y,t in D:
   if t=='minimal' and not args.minimum:continue
   for m in range(2):C.add(*[C.XOR(u,v) for u,v in zip(X[i][m],X[j][m])])
 gauge=[[C.new() for t in Q] for Q in options]
 for Q in gauge:
  C.add(*Q)
  for a,b in combinations(Q,2):C.add(C.NEG(a),C.NEG(b))
 if n2 and not args.nopair:
  assert n2==1 and cl[0]==cl[1] and chart['weight2']==[3]
  S=[];pair_ref=0
  for l in open(N+'_pair_options_m0.txt'):
   z,*v=l.split();v=list(map(int,v))
   if z=='profile':
    q=v[-2];continue
   if q!=case_id:continue
   a,b,c,d,p,res,*V=v;assert res==0 and a<c
   if any(not any(V[e]>>g&1 for g in options[e]) for e in range(7)):continue
   if args.pair_id is not None and pair_ref!=args.pair_id:
    pair_ref+=1;continue
   pair_ref+=1
   h=C.new();S.append(h)
   for t,y in enumerate(((a,b),(c,d))):
    for j,k in enumerate(y):
     for i,w in enumerate(X[t][j]):C.add(-h,w if k>>i&1 else -w)
   for e,W0 in enumerate(V):
    C.add(-h,*[v for g,v in zip(options[e],gauge[e]) if W0>>g&1])
  assert S, ('no pinned pair in canonical gauge',args.pair_id,pair_ref)
  print('literal compatible pairs',pair_ref,'kept',len(S),flush=True)
  C.add(*S)
 if args.exterior or args.outputflip:
  def forbid_native(A0,B0):
   for e,(a,b,c) in enumerate(F):
    for g,h in zip(options[e],gauge[e]):
     for x,y,z in G[g]:
      A,B=kron(a,x),kron(b,y)
      C.add(-h,*[(-v if A>>j&1 else v) for j,v in enumerate(A0)],*[(-v if B>>j&1 else v) for j,v in enumerate(B0)])
  for A0,B0 in X:forbid_native(A0,B0)
  if args.outputflip:
   outlabel=[sum(((u>>j)&1)<<i for i,u in enumerate(rr)) for j in range(10)]
   for i,j in combinations(range(10),2):
    if outlabel[i]!=outlabel[j]:continue
    ai,bi=X[i];aj,bj=X[j]
    am=[C.XOR(x,y) for x,y in zip(ai,aj)]
    bm=[C.XOR(x,y) for x,y in zip(bi,bj)]
    C.add(*am);C.add(*bm)
    for a0,b0 in ((ai,bm),(am,bj),(aj,bm),(am,bi)):forbid_native(a0,b0)
 DY=[[C.AND(t[0][j],t[1][k]) for j,k in product(range(16),repeat=2)] for t in X]
 def lin(A,mask):
  return [A[i] for i in bits(mask)]
 def parity_gate(A,g):
  if not A:return
  q=C.new()
  C.assert_parity([*A,q],False)
  C.add(C.NEG(g),C.NEG(q))
 blocks=[]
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
  blocks.append(blk)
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
 if args.triangle:
  assert code_id in (417,416) and rr[0]==7 and chart['weight3']==[7] and mask3.bit_count()==1
  P0=mask3.bit_length()-1
  Cache={}
  def null(A):
   B0={}
   for j in range(16):
    x=sum((a>>j&1)<<i for i,a in enumerate(A));y=1<<j
    while x:
     k=x.bit_length()-1
     if k not in B0:B0[k]=(x,y);break
     a,b=B0[k];x^=a;y^=b
    if not x:yield y
  O0=[[dy(a0,b0,4) for a0,b0,_ in F]]
  allV=[]
  for line in open(N+'_exact_low_word_bank_m0.txt'):
   q,p,r,*v=map(int,line.split())
   if q!=case_id or p!=P0:continue
   u=v[:7];G0=v[7:]
   if any(not any(G0[e]>>j&1 for j in options[e]) for e in range(7)):continue
   z=0
   for (a0,b0,_),m in zip(F,u):
    for outer in bits(dy(a0,b0,4)):
     i,j=divmod(outer,4)
     for inner in bits(m):
      k,l=divmod(inner,4)
      z^=1<<((4*i+k)*16+4*j+l)
   rows=[z>>(16*j)&65535 for j in range(16)]
   cols=[sum((x>>j&1)<<k for k,x in enumerate(rows)) for j in range(16)]
   assert len(echelon(rows))==len(echelon(cols))==r and r in (2,3)
   h=C.new();allV.append(h)
   for e,A0 in enumerate(blocks[0]):
    C.add(-h,*[v for j,v in zip(options[e],gauge[e]) if G0[e]>>j&1])
    for j,w in enumerate(A0):C.add(-h,w if u[e]>>j&1 else -w)
   if r==2:
    H=[C.new(),C.new()];C.add(-h,*H)
   else:H=[h,h]
   for m,S0 in enumerate((cols,rows)):
    L=list(null(S0));assert len(L)==16-r
    for j in range(3):
     for t in L:
      key=j,m,t
      if key not in Cache:
       s0=C.new();C.assert_parity([X[j][m][k] for k in bits(t)]+[s0],False);Cache[key]=s0
      C.add(-H[m],-Cache[key])
  C.add(*allV)
  print('native triangle covariance records',len(allV),'conditional marginal parities',len(Cache),flush=True)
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
  assert chart['weight4']==[t for t in range(1024) if t.bit_count()==4 and not xor(chart['quotient'][j] for j in bits(t))]
 BOUND=[('weight2',mask2),('weight3',mask3)]+([('weight4',mask4)] if mask4 is not None else [])
 for name,mask in BOUND:
  for u in chart[name]:
   L0=[vword(u,j) for j in range(5)]
   for p0 in range(32):
    if not mask>>p0&1:C.add(*[C.NEG(v) if p0>>j&1 else v for j,v in enumerate(L0)])
 if rectangle==9:
  sr=[d for c,l,low,bad,good in json.load(open(N+'_rect_shortening_m0.json')) if c==code_id for d,_ in bad]
  if sr:
   U=[(e,p) for e,p in selected]
   masks=[]
   for E0 in combinations(range(7),3):
    if xor(F[e][2] for e in E0):continue
    for a,b in combinations(range(1,16),2):
     K0=[(e,p) for e in E0 for p in (a,b,a^b)]
     if all(f[e]>>p&1 for e,p in K0):
      valid=[v for v in range(1,32) if all(not ((v&target[e,p]).bit_count()%2) for e,p in K0)]
      assert len(valid)==1;masks.append(valid[0])
   assert masks
   v0=masks[0]
   for d in sr:C.add(*[C.NEG(vword(d,j)) if v0>>j&1 else vword(d,j) for j in range(5)])
 stem=P/f'strassen_nested_quota5_ten_s11_sat_g{case_id}_c{code_id}'
 if args.triangle:stem=stem.with_name(stem.name+'_triangle')
 if args.pair_id is not None:stem=stem.with_name(stem.name+'_pair'+str(args.pair_id))
 if args.nopair:stem=stem.with_name(stem.name+'_nopair')
 if args.flip or args.minimum:stem=stem.with_name(stem.name+('_minimum' if args.minimum else '_flip'))
 if args.outputflip or args.exterior:stem=stem.with_name(stem.name+('_outputflip' if args.outputflip else '_exterior'))
 print('q5 geom',case_id,'code',code_id,'foot',f,'rectangle',rectangle,'masks',*(x.bit_count() for x in (mask2,mask3,mask4)),flush=True)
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
  assert len(T)==11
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
 p.add_argument('--triangle',action='store_true');p.add_argument('--pair-id',type=int);p.add_argument('--exterior',action='store_true');p.add_argument('--outputflip',action='store_true');p.add_argument('--flip',action='store_true');p.add_argument('--minimum',action='store_true');p.add_argument('--nopair',action='store_true');p.add_argument('--proof',action='store_true');p.add_argument('--conflicts',type=int,default=3000000);p.add_argument('--seconds',type=int,default=45)
 args=p.parse_args();main(args)
