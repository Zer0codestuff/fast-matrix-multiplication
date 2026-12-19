"""Combine whole exact seam trajectories as affine product-indicator trades; no pair-span freezing."""
from pathlib import Path
from itertools import product
import argparse,json,collections,time,subprocess,random
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add
from fmm_a492_verified_mixed_bridge_seed_generator import coeff
from fmm_a489_three_bridge_all_native_pair_cards_sat import Cnf
from fmm_a500_exact_macro_grade_dictionary_cover import atmost

def xor(xs):
 c=0
 for x in xs:c^=x
 return c

def solve_affine(S0,B,goal,out,secs):
 C=collections.defaultdict(lambda:[0,0]);N=max(S0.bit_length(),max((x.bit_length()for x in B),default=0));
 for j in range(N):
  g=sum(((b>>j)&1)<<i for i,b in enumerate(B));C[g][(S0>>j)&1]+=1
 const=C.pop(0,[0,0])[1];w=[]
 for g,(a,b) in C.items():
  const+=min(a,b);
  if a!=b:w.append((g,abs(a-b),a<b))
 if const>goal:return dict(status='unsat-constant',constant=const,pattern_count=len(C))
 # Weighted SAT by reusing the same literal in a unary cardinal encoding; fits modest active cost.
 G=Cnf();Y=[G.var()for _ in B];H=[]
 for h,w0,flip in w:
  x=G.xor([Y[i]for i in pos(h)]+[flip]);H += [x]*w0
 atmost(G,H,goal-const);f=out.with_suffix('.xcnf');G.write(f);status='incomplete';log='';res=None
 try:
  q=subprocess.run(['../astra-F/sat-local/cms/build/cryptominisat5','--maxtime',str(secs),'--verb','0',str(f)],capture_output=True,text=True,timeout=secs+6);status={10:'sat',20:'unsat'}.get(q.returncode,status);log=q.stdout+q.stderr
 except subprocess.TimeoutExpired as e:log=(e.stdout or b'').decode()+'\n'
 with out.with_suffix('.log').open('x')as fp:fp.write(log)
 if status=='sat':
  R={int(w)for l in log.splitlines()if l.startswith('v ')for w in l.split()[1:]};x=S0^xor(b for i,b in enumerate(B)if Y[i]in R);assert x.bit_count()<=goal;res=x
 return dict(status=status,constant=const,pattern_count=len(C),weighted_length=len(H),variables=G.n,clauses=len(G.c),xor_clauses=len(G.x),combination_hex=hex(res)if res is not None else None)

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('base',type=Path);p.add_argument('out',type=Path);p.add_argument('--add',type=Path,action='append',default=[]);p.add_argument('--seconds',type=int,default=80);a=p.parse_args();d=json.loads(a.source.read_bytes());T=list(next(iter(read(a.base))));E=coeff(T,49,63,63);R=[set(T)];m0=[]
 for z in d['states']:
  S=set(map(tuple,z['terms']));assert len(S)==z['rank']and coeff(S,49,63,63)==E;R.append(S);m0.append(z['rank'])
 for f in a.add:
  S=set(next(iter(read(f))));assert coeff(S,49,63,63)==E;R.append(S);m0.append(len(S))
 K=sorted(set.union(*R));I={z:i for i,z in enumerate(K)};bits=[sum(1<<I[z]for z in S)for S in R];S0=bits[0];B0={};V=[];links=[];
 for j,v in enumerate(bits[1:],1):
  x=v^S0;
  if add(B0,x,0)is None:V.append(x);links.append(j)
 print('affine family',len(R),'universe',len(K),'dimension',len(V),'frozen',len(set.intersection(*R)),'states',collections.Counter(m0),flush=True);
 ans=solve_affine(S0,V,312,a.out,a.seconds);W=None
 if ans.get('combination_hex')is not None:
  w=int(ans['combination_hex'],16);X=[K[i]for i in pos(w)];assert coeff(X,49,63,63)==E;J=a.out.with_name(a.out.stem+f'-BINARY-RANK{len(X)}.json');
  with J.open('x')as fp:json.dump(dict(n=[7,7,9],m=len(X),**{c:[[zz[r]>>p&1 for p in range([49,63,63][r])]for zz in X]for r,c in enumerate('uvw')}),fp,separators=(',',':'));fp.write('\n');
  W=str(J)
 print(ans,flush=True)
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),base=str(a.base),add=[str(f)for f in a.add],family_count=len(R),universe=len(K),affine_dimension=len(V),independent_variants=links,frozen=len(set.intersection(*R)),result=ans,witness=W,scope='Exact F2 affine combinations of all verified full-size reductions, including rank314/315 detours and genuinely crossed rank313 variants. Supports are full rank-one triples, not pair spans. A constant-term-plus-weighted-XOR minimum SAT at 312 includes all overlapping patch XORs, not just disjoint reductions; timeout explicit and no closure under arbitrary tensor changes.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
