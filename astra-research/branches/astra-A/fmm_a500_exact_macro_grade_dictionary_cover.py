"""Exact rank≤59 cover in a low-dimensional mixed WU grade dictionary with free output coefficients."""
from pathlib import Path
from itertools import product,combinations
import argparse,json,subprocess,collections,random
from fmm_a498_exact_offdiagonal_grade_lifts import word,grade,contacts,lifts,ix
from fmm_a499_mixed_core_rank61_62_pool import basis
from fmm_a489_three_bridge_all_native_pair_cards_sat import Cnf
from fmm_a492_verified_mixed_bridge_seed_generator import coeff

def bx(Z):
 B={};F=[]
 for i,x in enumerate(Z):
  y=x;c=1<<i
  while y:
   k=y.bit_length()-1
   if k not in B:B[k]=(y,c);break
   z,t=B[k];y^=z;c^=t
  if not y:F.append(c)
 return B,F

def coordinates(x,B):
 c=0
 while x:
  k=x.bit_length()-1
  if k not in B:return None
  y,u=B[k];x^=y;c^=u
 return c

def ground(Z):return [z for z in range(len(Z))]

def xor(xs):
 x=0
 for z in xs:x^=z
 return x

def or2(S,a,b):return S.neg(S.AND(S.neg(a),S.neg(b)))

def atmost(S,ys,k):
 assert k>=0
 if len(ys)<=k:return
 # Track the smaller of used≤k and unused≥n−k by saturating a unary count.
 if k<=len(ys)-k:
  U=[True]+[False]*(k+1)
  for y in ys:
   U=[True]+[or2(S,U[j],S.AND(y,U[j-1]))for j in range(1,len(U))]
  S.cl(S.neg(U[-1]))
 else:
  U=[True]+[False]*(len(ys)-k)
  for y in ys:
   U=[True]+[or2(S,U[j],S.AND(S.neg(y),U[j-1]))for j in range(1,len(U))]
  S.cl(U[-1])

def solve(D,T,out,secs,maxrank):
 raw=[word(u,w,24)for u,w in D];Z=[xor(word(u,w,24)for u,v,w in T if v>>j&1)for j in range(27)]; B,K=bx(raw);Y=[coordinates(t,B)for t in Z];
 if any(y is None for y in Y):return dict(status='target-not-in-span',dictionary=len(D),span_rank=len(B));
 S=Cnf();F=[{j for j in ix(c)}for c in K];C=[]
 for j,y in enumerate(Y):
  X=[S.var()for _ in K];
  C.append([S.xor([bool(y>>i&1)]+[v for k,v in enumerate(X)if i in F[k]])for i in range(len(D))]);
 live=[S.var()for z in D];
 for i,a in enumerate(live):
  Q=[row[i]for row in C];
  for q in Q:S.cl(a,S.neg(q))
  S.cl(-a,*Q)
 atmost(S,live,maxrank);bridge=[live[i]for i,(u,w)in enumerate(D)if len(contacts(u,w,4,6))>=2];
 # At least 3 genuine bridge dyads independent of output freedom.
 atmost(S,[S.neg(x)for x in bridge],len(bridge)-3);
 f=out.with_suffix('.xcnf');S.write(f);status='incomplete';log='';res=None
 try:
  q=subprocess.run(['../astra-F/sat-local/cms/build/cryptominisat5','--maxtime',str(secs),'--verb','0',str(f)],capture_output=True,text=True,timeout=secs+6);status={10:'sat',20:'unsat'}.get(q.returncode,status);log=q.stdout+q.stderr
 except subprocess.TimeoutExpired as e:log=(e.stdout or b'').decode()+'\n'
 with out.with_suffix('.log').open('x')as fp:fp.write(log)
 f.unlink()
 if status=='sat':
  V={int(x)for line in log.splitlines()if line.startswith('v ')for x in line.split()[1:]};F=lambda x:x if type(x)==bool else x in V;
  R=[(u,sum(F(C[j][i])<<j for j in range(27)),w)for i,(u,w)in enumerate(D)];res=[(u,v,w)for u,v,w in R if v];assert len(res)<=maxrank and coeff(res,24,27,24)==coeff(T,24,27,24)
 return dict(status=status,dictionary=len(D),span_rank=len(B),free_rank=len(K),bridge_candidates=len(bridge),scheme=res,variables=S.n,clauses=len(S.c),xor_clauses=len(S.x))

def expand(G):
 S=[0];
 for q in G:S.extend([x^q for x in S]);
 return S[1:]

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=10);p.add_argument('--maxcases',type=int,default=8);p.add_argument('--dim',type=int,default=7);p.add_argument('--max-dict',type=int,default=930);a=p.parse_args();d=json.loads(a.source.read_bytes());T=d['pool'][0]['terms'];z=json.loads(Path(d['source']).read_bytes());native0=set()
 for a0 in z['seeds']:
  for u,v,w in a0['seed']:
   if not grade(u,w,4,6):native0.add((u,w))
 fields={};base=d['grade_groups'];
 for B in base:
  b=tuple(B['grade']);
  if len(b)<=a.dim:fields.setdefault(b,set()).update(B['states']);
 # Finite pool-pair pilot: use state-certifiable grade spans and nearby unions. Keeping q≤dim gives full mixed saturation.
 A=sorted(base,key=lambda q:(-max(d['pool'][j]['bridges']for j in q['states']),len(q['grade'])));R=random.Random(500);P=A[:100]+R.sample(A[100:],min(45,max(0,len(A)-100)));
 for B,C in combinations(P,2):
  b=basis((*B['grade'],*C['grade']));
  if len(b)<=a.dim:fields.setdefault(b,set()).update(B['states']+C['states']);
 memo={};
 def get(q):
  if q not in memo:memo[q]=lifts(q,4,6)
  return memo[q]
 candidate=[];stats=collections.Counter();
 for B,ids in fields.items():
  q=len(B)
  if q<3:stats['dimension_at_most_two']+=1;continue
  sol=expand(B);A0={t for z0 in sol for t in get(z0)};bridge=[(u,w)for u,w in A0 if len(contacts(u,w,4,6))>=2];
  if len(bridge)<3:stats['too_few_bridges']+=1;continue
  S=native0|A0|{(u,w)for i in ids for u,v,w in d['pool'][i]['terms']if not grade(u,w,4,6)}
  if len(S)>a.max_dict:stats['dictionary_cap']+=1;continue
  others=basis(grade(u,w,4,6)for u,w in A0 if len(contacts(u,w,4,6))<2);stats['solvable_dictionary']+=1;
  candidate.append((q,-len(bridge),-len(others),len(S),B,sorted(S),len(ids)))
 candidate.sort();C=[];print('preflight',stats,'candidates',len(candidate),flush=True);
 for i,(q,h,b,n,B,D,N) in enumerate(candidate[:a.maxcases]):
  out=a.out.with_name(a.out.stem+f'-case{i:02d}.json');ans=solve(D,T,out,a.seconds,59);ans.update(grade=B,grade_dimension=q,source_states=N,eligible_nonbridge_grade_rank=-b)
  with out.open('x')as f:json.dump(ans,f,separators=(',',':'));f.write('\n')
  C.append(dict(path=str(out),status=ans['status'],rank=ans['span_rank'],size=ans['dictionary'],grade_dimension=q,bridge=-h));print(C[-1],flush=True)
  if ans['status']=='sat':break
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),statuses=stats,cases=C,scope='For tested small off-diagonal grade spaces, includes every possible mixed rank-one lift with free output weights; pure dictionary is a bounded native/actual-state catalogue, not the full pure rectangles. Exact target cover with cardinality ≤59; timeout is incomplete.'),f,separators=(',',':'));f.write('\n')
if __name__=='__main__':main()
