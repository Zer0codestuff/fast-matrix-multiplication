"""Align four exact MM cores by separable V maps and check any rank<60 macro witness."""
from pathlib import Path
from itertools import product
import argparse,json,subprocess
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add

def xor(xs):
 r=0
 for x in xs:r^=x
 return r

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('coupling',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=58);p.add_argument('--seed',type=int,default=474);p.add_argument('--excess',type=int,default=3);p.add_argument('--slots',default='');p.add_argument('--runs',type=int,default=2200);a=p.parse_args();Z=json.loads(a.source.read_bytes());G=json.loads(a.coupling.read_bytes());C=Z['cores'];assert len(C)==4 and all(q['mode_permutation']==[2,1,0] for q in C) # cycle around V=1 gives (2,1,0)
 z0=json.loads(Path(Z['source']).read_bytes());z1=json.loads(Path(z0['source']).read_bytes());z2=json.loads(Path(z1['source']).read_bytes());N=json.loads(Path(z2['source']).read_bytes());orig=next(iter(read(Path(z2['source']))));n=N['n'];dims=[len(N[k][0])for k in 'uvw'];
 def mv(C,x):return xor(C[i]for i in pos(x))
 def trans(A):return [sum(((x>>i)&1)<<j for j,x in enumerate(A))for i in range(len(A))]
 def inverse(A):
  d=len(A);D={mv(A,x):x for x in range(1<<d)};assert len(D)==1<<d;return [D[1<<i]for i in range(d)]
 def tensor(T,d0,d1,d2):
  A=[0]*d2
  for u,v,w in T:
   x=sum(v<<(d1*i)for i in pos(u));
   for j in pos(w):A[j]^=x
  return A
 def lift3(P):
  return [sum((1<<l)<<(2*j)for j in pos(P[i]))for i,l in product(range(3),range(2))]
 T=[tuple(t)for t in C[3]['canonical_slots']];D=[[]for _ in range(3)];map_rec=G['triple_maps'][3];assert map_rec['external']==3 and map_rec['rank_others']==27;links={q['target']:q for q in map_rec['map_blocks']};
 for i,q in enumerate(C):
  u,v,w=q['lift_columns'];
  if i!=3:
   L=links[i]['columns'];F=[]
   for j,a0 in product(range(3),range(3)):
    F.append(sum(((L[3*a0+b]>>(3*j+k))&1)<<(3*k+b)for k,b in product(range(3),range(3))));
   j0=next(i0 for i0,x in enumerate(F) if x);k0=(F[j0]&-F[j0]).bit_length()-1;X0=sum(((f>>k0)&1)<<j for j,f in enumerate(F));Y0=F[j0];
   assert all(f==(Y0 if X0>>j&1 else 0)for j,f in enumerate(F))
   P=[sum(((X0>>(3*j+a0))&1)<<j for j in range(3))for a0 in range(3)];Q=[sum(((Y0>>(3*k+b))&1)<<k for k in range(3))for b in range(3)];
   assert all(L[3*j+k]==sum(1<<(3*a0+b)for a0,b in product(pos(P[j]),pos(Q[k])))for j,k in product(range(3),range(3)))
   PU=lift3(trans(inverse(P)));PW=lift3(trans(inverse(Q)));u=[mv(u,x)for x in PU];w=[mv(w,x)for x in PW];v=[mv(v,x)for x in L]
  D[0].extend(u);D[2].extend(w)
  if i!=3:D[1].extend(v)
 assert all(len(set(A))==len(A) for A in D);assert all(len(D[i])==(24 if i!=1 else 27)for i in range(3));M=[]
 for p in range(4):
  for u,v,w in T:M.append((u<<(6*p),v<<(9*p)if p<3 else v|(v<<9)|(v<<18),w<<(6*p)))
 slots=list(map(int,a.slots.split(','))) if a.slots else list(range(15)); assert len(set(slots))==len(slots) and all(0<=j<15 for j in slots); M0=M; M=[M[15*i+j]for i in range(4)for j in slots]; P0=set(i for q in C for i in q['slots']);assert len(P0)==60;
 def lift(T):
  Q=[]
  for u,v,w in T:Q.append((mv(D[2],w),mv(D[1],v),mv(D[0],u)))
  return Q
 assert tensor(lift(M0),*dims)==tensor([orig[i]for i in sorted(P0)],*dims)
 f=a.out.with_suffix('.txt');
 with f.open('x')as fp:print(len(M),file=fp);[print(*x,file=fp)for x in M]
 with f.open()as fp:r=subprocess.run(['tmp/fmm_a476_coupled_macro_cross_beam',str(a.seconds),str(a.seed),str(a.runs),str(a.excess)],stdin=fp,capture_output=True,text=True,timeout=a.seconds+9,check=True)
 a.out.with_suffix('.log').open('x').write(r.stdout+r.stderr);L=r.stdout.splitlines();win=None;alt=None
 for j,l in enumerate(L):
  if not (l.startswith('WIN ')or l.startswith('ALTERNATIVE ')):continue
  length=int(l.split()[1]);X=[tuple(map(int,x.split()))for x in L[j+1:j+1+length]];assert tensor(X,24,27,24)==tensor(M,24,27,24);Y=lift(X)+lift([M0[15*i+j]for i in range(4)for j in range(15)if j not in slots])+[x for i,x in enumerate(orig)if i not in P0];assert tensor(Y,*dims)==tensor(orig,*dims)
  h=a.out.with_name(a.out.stem+f'-BINARY-RANK{len(Y)}.json');
  with h.open('x')as fp:json.dump(dict(n=n,m=len(Y),**{c:[[z[i]>>k&1 for k in range(dims[i])]for z in Y]for i,c in enumerate('uvw')}),fp,separators=(',',':'));fp.write('\n')
  m0=dict(path=str(h),total_rank=len(Y),macro_rank=length,noncanonical_terms=len(set(X)-set(M)))
  if l.startswith('WIN '):win=m0
  else:alt=m0
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),coupling=str(a.coupling),macro_slots=sorted(P0),compact_dims=[24,27,24],selected_core_slots=slots,random_seed=a.seed,outcome=[r for r in L if r.startswith('DONE ')],witness=win,alternative=alt,global_lift=D,scope='Four exact multiplication core tensors align to the same 15-term seed and the fourth output is the sum of the others. Bounded beam with deliberate nonmonotone cross-block flips and independent anti-backtracking; selected smaller packets lifted as raw signed-basis checks mod 2. All saved positives and equal-rank alternatives independently reexpand both compact macro tensor and actual full multiplication tensor. Absence of witness does not bound rank.'),f,separators=(',',':'));f.write('\n')
 print(dict(witness=win,alternative=alt,outcome=[x for x in L if x.startswith('DONE ')]),flush=True)
if __name__=='__main__':main()
