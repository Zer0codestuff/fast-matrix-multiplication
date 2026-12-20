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
 if args.doubles==1: q=(1,1,2,3,4,5,6,7);tw=[3]
 else:q=(1,1,2,2,4,5,6,7);tw=[3,12]
 rr=tw[:]
 for u in range(1,256):
  if u.bit_count()!=3 or xor(q[i] for i in bits(u)):continue
  if len(echelon(rr+[u]))>len(rr):rr.append(u)
 assert len(rr)==5 and all(xor(q[i] for i in bits(u))==0 for u in rr)
 C=CNF(native=True)
 X=[[[C.new() for j in range(16)] for a in range(2)] for t in range(8)]
 Y=[[C.new() for j in range(5)] for t in range(5)]
 for p in X:
  for a in p:C.add(*a)
 # Sort the two terms in each doubled quotient class without losing any model.
 for b in tw:
  p,q=[X[t] for t in bits(b)];t=True
  for x,y in zip(sum(p,[]),sum(q,[])):
   C.add(C.NEG(t),C.NEG(x),y);t=C.AND(t,C.NEG(C.XOR(x,y)))
  C.add(C.NEG(t))
 DY=[[C.AND(t[0][j],t[1][k]) for j,k in product(range(16),repeat=2)] for t in X]
 check=[i for i in range(256) if i not in P0]
 for i,u in enumerate(rr):
  R=[DY[j] for j in bits(u)]
  for j in check:
   C.assert_parity([A0[k] for A0 in R for k,(b,d) in enumerate(V) if b>>j&1],False)
  for j,t in zip(T,target):
   C.assert_parity([A0[k] for A0 in R for k,(b,d) in enumerate(V) if d>>j&1]+[Y[i][h] for h in bits(t)],False)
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
 stem=P/f'strassen_nested_quota3_eight_fano_sat_geom{i}_gauge{args.gauge}_d{args.doubles}'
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
  B=[sum(1<<j for j,v in enumerate(q) if v in sol) for q in Y]
  B=echelon(B);assert len(B)==5
  cwords=[xor(rr[i] for i in bits(reduce(B,1<<j)[1])) for j in range(5)]
  E=[(*s,xor(J[j] for j,t in enumerate(cwords) if t>>i&1)) for i,s in enumerate(E)]
  assert all(all(x) for x in E)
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
 p.add_argument('--doubles',type=int,choices=(1,2),default=1);p.add_argument('--foot',type=int,default=0);p.add_argument('--rank2',type=int,default=1);p.add_argument('--gauge',type=int,default=0);p.add_argument('--seconds',type=int,default=80)
 main(p.parse_args())
