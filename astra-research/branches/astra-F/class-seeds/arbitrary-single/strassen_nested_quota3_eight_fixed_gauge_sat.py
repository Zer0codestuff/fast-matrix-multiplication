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
 i=allowed[args.foot];f=R[i];assert tuple(f[:7])==tuple(D['reps'][i][0])
 C0=[set(c for a,b,c in p) for p in G]
 options=[[g for g,q in enumerate(C0) if set(bits(x))<=q] for x in f[:7]]
 sel=[options[j][(args.gauge>>(5*j))%len(options[j])] for j in range(7)]
 D0=[(kron(A,a),kron(B,b),kron(C,c)) for e,(A,B,C) in enumerate(F) for a,b,c in G[sel[e]]]
 T=[7*e+j for e,g in enumerate(sel) for j,(_,_,c) in enumerate(G[g]) if f[e]>>c&1]
 assert len(T)==9
 Y=echelon(D0[j][2] for j in T)
 assert len(Y)==5
 J=[]
 for j in T:
  if len(echelon(J+[D0[j][2]]))>len(J):J.append(D0[j][2])
 P0=echelon(dy(a,b) for a,b,c in D0);P1=echelon(J);assert len(P0)==49
 V=[reduce(P0,1<<i) for i in range(256)]
 spanv=[xor(J[j] for j in bits(c)) for c in range(32)]
 target=[reduce(P1,D0[j][2])[1] for j in T]
 code=echelon(D0[j][2] for j in T);ref=[]
 for j in T:
  v=D0[j][2]
  if len(echelon(ref+[v]))>len(ref):ref.append(v)
 assert ref==J
 C=CNF(native=True)
 X=[[[C.new() for j in range(n)] for n in (16,16,5)] for _ in range(8)]
 for p in X:
  for a in p:C.add(*a)
 # Sort output words first; the left/right factors break ties.
 for A,B in zip(X,X[1:]):
  t=True
  for a,b in zip(sum(A[::-1],[]),sum(B[::-1],[])):
   C.add(C.NEG(t),C.NEG(a),b);t=C.AND(t,C.NEG(C.XOR(a,b)))
  C.add(C.NEG(t))
 check=[i for i in range(256) if i not in P0]
 for p in X:
  Rxy=[C.AND(p[0][j],p[1][k]) for j,k in product(range(16),repeat=2)]
  E=[]
  for j in check:
   q=False
   for k,(b,d) in enumerate(V):
    if b>>j&1:q=C.XOR(q,Rxy[k])
   E.append(q)
  C.add(*E)
 # All pair slices lie in W, with prescribed incidence at the nine omitted slots.
 for h in range(5):
  A=[[C.AND(C.AND(p[0][j],p[1][k]),p[2][h]) for j,k in product(range(16),repeat=2)] for p in X]
  for j in check:
   C.assert_parity([A0[k] for A0 in A for k,(b,d) in enumerate(V) if b>>j&1],False)
  for j,t in zip(T,target):
   C.assert_parity([A0[k] for A0 in A for k,(b,d) in enumerate(V) if d>>j&1],bool(t>>h&1))
 # At selected no-coloop footprints no rank-one correction can have nonzero incidence.
 # Rank-two admissibility taken from exact universal footprint incidence bound.
 for v in range(1,32):
  ar=[]
  for t in X:
   b=False
   for j in bits(v):b=C.XOR(b,t[2][j])
   ar.append(b)
  C.add(C.tally(ar,2 if f[12]>>v&1 else 3))
 stem=P/f'strassen_nested_quota3_eight_fixed_sat_geom{i}_gauge{args.gauge}'
 L=[' '.join(map(str,row+[0])) for row in C.clauses]
 L+=['x'+' '.join(map(str,([R[0] if z else -R[0]]+R[1:]+[0]))) for R,z in C.xors]
 file=stem.with_suffix('.xcnf');file.write_text(f'p cnf {C.n} {len(L)}\n'+'\n'.join(L)+'\n')
 print('geom',i,'foot',f[:7],'gauges',sel,'cnf',C.n,len(C.clauses),len(C.xors),flush=True)
 bin=[x for x in (P.parent.parent/'sat-local/cms/build').rglob('cryptominisat5') if x.is_file()];assert len(bin)==1
 run=subprocess.run([str(bin[0].resolve()),'--verb=0','--threads=1','--maxtime='+str(args.seconds),str(file)],capture_output=True,encoding='utf-8',timeout=args.seconds+15)
 rep=run.stdout+run.stderr
 stem.with_suffix('.log').write_text(rep)
 val=True if 's SATISFIABLE' in rep else False if 's UNSATISFIABLE' in rep else None
 out=None
 if val:
  sol={int(x) for l in rep.splitlines() if l.startswith('v ') for x in l.split()[1:] if int(x)>0}
  E=[tuple(sum(1<<j for j,v in enumerate(a) if v in sol) for a in t) for t in X]
  E=[(a,b,spanv[c]) for a,b,c in E]
  corrections=[0]*49
  for a,b,c in E:
   _,w=reduce(P0,dy(a,b))
   for j in bits(w):corrections[j]^=c
  allterms=E+[(a,b,c^corrections[j]) for j,(a,b,c) in enumerate(D0) if c^corrections[j]]
  assert len(allterms)<=48 and not any(D0[j][2]^corrections[j] for j in T)
  assert xor(tens(*t) for t in allterms)==xor(tens(*t) for t in D0)
  out=allterms
 stem.with_suffix('.json').write_text(json.dumps({'geom':i,'gauges':sel,'foot':f[:7],'sat':val,'terms_mod2':out},separators=(',',':'))+'\n')
 print('exact status',val,flush=True)
if __name__=='__main__':
 p=argparse.ArgumentParser()
 p.add_argument('--foot',type=int,default=0);p.add_argument('--rank2',type=int,default=1);p.add_argument('--gauge',type=int,default=0);p.add_argument('--seconds',type=int,default=80)
 main(p.parse_args())
