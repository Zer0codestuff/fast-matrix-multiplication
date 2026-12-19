"""Specific 28→27 search: known nonclosed native seven-packets plus six-flag supersets."""
from pathlib import Path
from itertools import product
from fractions import Fraction
import argparse,subprocess,json,time
import fmm_a588_arbitrary_six_flag_macro_lowers as A
from fmm_a546_recursive_support_loss_for_exceptional_quotients import compact,project
from fmm_a545_exceptional_quotient_capacity_lower_bounds import flag
from fmm_a492_verified_mixed_bridge_seed_generator import coeff

def compact_lift(Z):
 from fmm_a546_recursive_support_loss_for_exceptional_quotients import modal
 P=modal(Z,[6,9,6]);keys=[sorted(p)for p in P];return [[p[j]for j in k]for p,k in zip(P,keys)]

def macro(Z,D):
 d,e,f=D;R=[]
 for k in range(4):
  for u,v,w in Z:
   V=v<<(e*k)if k<3 else v|(v<<e)|(v<<(2*e));
   R.append((u<<(d*k),V,w<<(f*k)))
 return R,(4*d,3*e,4*f)
def lower(Z,D):
 b,R=A.try_bound(Z,D,all_proj=True)
 if b>A.TARGET:return b
 for k in range(3):
  for E in flag(D[k],1):
   Y,F=project(Z,D,k,E);g=max((D[i]-F[i])*Fraction(3 if i==1 else 4,4)for i in range(3)if i!=k)
   if not g:continue
   v,R=A.try_bound(Y,F,all_proj=True);b=max(b,g+v)
   if b>A.TARGET:return b
 return b
def main():
 P=argparse.ArgumentParser();P.add_argument('out',type=Path);P.add_argument('--seconds',type=int,default=65);a=P.parse_args();A.TARGET=Fraction(27,4)
 old=json.loads(Path('FMM-A467-local-mm-core-physical-gauge-orbits.json').read_text())['cores'][3]['canonical_slots']
 extra=json.loads(Path('FMM-A578-recovered-E14-two-private-dependencies.json').read_text())['binary'];L=[];Q=[];seen=set()
 for e in json.loads(Path('FMM-A481-one-block-substitution-koszul-size7.json').read_text())['results']:
  if e['bound']>=28:continue
  for pack,px in e['members']:
   U=tuple(pack)
   if U in seen:continue
   seen.add(U);L.append(('native',U,[tuple(old[i])for i in U]))
 for i in range(9):L.append(('E14-plus',tuple([i]+list(range(9,15))),[tuple(extra[j])for j in [i]+list(range(9,15))]))
 for name,ids,Z in L:
  T,D=compact(Z,[6,9,6]);b=lower(T,D);print(name,ids,D,b,flush=True)
  if b>A.TARGET:continue
  X,F=macro(T,D);Q.append(dict(name=name,ids=ids,dims=F,local_dims=D,packet=Z,compact=T,integer_candidate_if_lifted=True,seed=X,lower=str(b)))
 f=a.out.with_suffix('.txt')
 with f.open('x')as fp:
  print(len(Q),file=fp)
  for q in Q:
   print(27,len(q['seed']),file=fp)
   for z in q['seed']:print(*z,file=fp)
 R=[]
 if Q:
  with f.open()as fp:r=subprocess.run(['tmp/fmm_a547_output_quotient_rank_search',str(a.seconds),'589','120000'],stdin=fp,capture_output=True,text=True,timeout=a.seconds+8,check=True)
  a.out.with_suffix('.log').open('x').write(r.stdout+r.stderr);L0=r.stdout.splitlines()
  for i,t in enumerate(L0):
   if not t.startswith(('WIN ','BETTER ')):continue
   msg,s0,n0=t.split();s=int(s0);n=int(n0);Z=[tuple(map(int,p.split()))for p in L0[i+1:i+1+n]];
   assert coeff(Z,*Q[s]['dims'])==coeff(Q[s]['seed'],*Q[s]['dims'])
   R.append(dict(result=msg,seed_index=s,rank=n,terms=Z))
 with a.out.open('x')as fp:json.dump(dict(seeds=Q,results=R,scope='Known nonclosed native seven-packets, and all E14 low-private six flags plus one additional term. Every target matrix evaluated exactly over F2; only a verified length 27 gives a positive patch, time or search absence no lower bound.'),fp,indent=2);fp.write('\n')
 print('done',len(Q),[(q['seed_index'],q['rank'])for q in R],flush=True)
if __name__=='__main__':main()
