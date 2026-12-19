from pathlib import Path
from itertools import product
import argparse,json,subprocess,collections
from fmm_a492_verified_mixed_bridge_seed_generator import coeff
from fmm_a498_exact_offdiagonal_grade_lifts import grade,contacts,lifts
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import rank

def basis(Z):
 B={}
 for x in Z:
  while x:
   i=x.bit_length()-1
   if i not in B:B[i]=x;break
   x^=B[i]
 for k in sorted(B):
  for j in sorted(B):
   if j>k and B[j]>>k&1:B[j]^=B[k]
 return tuple(sorted(B.values()))

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=80);p.add_argument('--seed',type=int,default=499);p.add_argument('--runs',type=int,default=8000);p.add_argument('--max-rank',type=int,default=65);a=p.parse_args();d=json.loads(a.source.read_bytes());M=[x['seed']for x in d['seeds'] if len(x['seed'])<=a.max_rank];assert M;f=a.out.with_suffix('.txt');
 with f.open('x')as fp:
  print(len(M),file=fp)
  for X in M:
   print(len(X),file=fp);[print(*x,file=fp)for x in X]
 exe='tmp/fmm_a499_mixed_core_rank61_62_pool';
 with f.open()as fp:r=subprocess.run([exe,str(a.seconds),str(a.seed),str(a.runs),str(a.max_rank)],stdin=fp,capture_output=True,text=True,timeout=a.seconds+10,check=True);
 a.out.with_suffix('.log').open('x').write(r.stdout+r.stderr);L=r.stdout.splitlines();F=coeff(M[0],24,27,24);R=[];Z={};ct=collections.Counter();
 for j,l in enumerate(L):
  if not (l.startswith('POOL ')or l.startswith('WIN ')or l.startswith('NEW_MIXED ')):continue
  length=int(l.split()[1]);X=[tuple(map(int,x.split()))for x in L[j+1:j+1+length]];assert coeff(X,24,27,24)==F;
  B=basis(grade(u,w,4,6)for u,v,w in X);h=sum(len(contacts(u,w,4,6))>=2 for u,v,w in X);ct[length,len(B),h]+=1;R.append(dict(rank=length,grade=B,bridges=h,terms=X));Z.setdefault(B,[]).append(len(R)-1);
  if length<60:print('POTENTIAL WIN',len(R)-1,flush=True)
 out=dict(source=str(a.source),outcome=[r for r in L if r.startswith(('DONE ','PROFILE '))],pool=R,grade_groups=[dict(grade=B,states=ids)for B,ids in Z.items()],census=[[*k,v]for k,v in sorted(ct.items())],scope='All retained raw macros expand exactly. Grouped by row-reduced off-diagonal WU grade subspace; bridging incidence counts distinguish genuinely diagonal-saving terms from other mixed pairs. Pool sampling does not bound rank.')
 print(out['outcome'],out['census'],'groups',len(Z),flush=True);
 with a.out.open('x')as f:json.dump(out,f,separators=(',',':'));f.write('\n')
if __name__=='__main__':main()
