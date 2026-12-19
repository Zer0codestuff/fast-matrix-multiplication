"""Exhaust all 2^18 core-preserving U,W retractions of the remaining diagonal twists."""
from pathlib import Path
from itertools import product
import argparse,json,subprocess,time
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add,in_span
from fmm_a396_coset_packet_koszul import compact
from fmm_a414_Vquot_matrix_algebra_structure import span,cols,rows,basis,xor

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('core',type=Path);p.add_argument('out',type=Path);p.add_argument('--only',nargs='*',type=int);a=p.parse_args();start=time.monotonic();Z=json.loads(a.source.read_bytes());C=json.loads(a.core.read_bytes());B0=json.loads(Path(Z['source']).read_bytes());T=next(iter(read(Path(B0['source']))));S=[int(w,16)for w in B0['image_rows']];K=B0['raw_pivots'];old=B0['packet'];
 def comp(x,i):return sum(((x>>b)&1)<<k for k,b in enumerate(K[i]))
 def change(j,dim):
  W,X=compact([T[i][j]for i in old]);assert W==dim;B={}
  for x,y in zip((comp(T[i][j],j)for i in old),X):add(B,x,y)
  assert len(B)==dim
  def ax(x):
   y=0
   while x:
    w,z=B[(x&-x).bit_length()-1];x^=w;y^=z
   return y
  return ax
 UU=change(0,7);WW=change(2,8);Ub=C['core_U'];Wb=C['core_W'];U=dict(zip(span(Ub+[C['fixed_kill_direction_u']]),range(128)));W=dict(zip(span(Wb+C['fixed_kill_direction_w']),range(256)));assert len(U)==128 and len(W)==256
 P=[U[UU(1<<j)]for j in range(7)];Q=[W[WW(1<<j)]for j in range(8)]
 def f(u,w,n):return sum(w<<(n*i)for i in pos(u))
 N=[f(u,w,8)for u in P for w in Q];D=[xor(N[j]for j in pos(v))for v in S];
 q0,q1=map(lambda x0:W[WW(comp(x0,2))],(0x20,0x1000));v0,v1=map(lambda s:comp(T[s][1],1),(302,300));
 base=json.loads(Path(C['source']).read_bytes());s0=[int(x,16)for x in base['max_core_cases'][0]['ambient_slice_basis']];
 def project_c(x,n):return xor(f(U[1<<i],W[1<<j],n)for i,j in (divmod(k,8)for k in pos(x)))
 core=[project_c(x,6)for x in s0];core8=[project_c(x,8)for x in s0];assert len(basis(core))==len(basis(core8))==9
 R=[];H=[(r,p[1]//128)for r in Z['unclosed_representatives']for p in r['orbit']if p[0]==2 and p[1]//128==p[1]%128];G={}
 for r,x in H:G.setdefault(tuple(r['rep']),(r,x))
 assert len(G)==20
 A={}
 for idx,(r,x)in enumerate(G.values()):
  if a.only is not None and idx not in a.only:continue
  u=U[UU(x)];Y=[d^(f(u,q0,8)if v0>>i&1 else 0)^(f(u,q1,8)if v1>>i&1 else 0)for i,d in enumerate(D)];B={};
  for c in core8:add(B,c,0)
  E=[]
  for d in Y:
   if add(B,d,0)is None:E.append(d)
  assert len(E)==5 and len(B)==14;A[idx]=(r,x,E)
 out=a.out.with_suffix('.txt');
 with out.open('x')as fp:
  print(len(A),file=fp);print(*core,file=fp);
  for i,(r,x,E)in A.items():print(i,len(E),*E,file=fp)
 with out.open()as fp:v=subprocess.run(['tmp/fmm_a419_retractions_rankone_fiber_opt'],stdin=fp,capture_output=True,text=True,timeout=80,check=True)
 out.with_suffix('.log').open('x').write(v.stdout+v.stderr);R={}
 for l in v.stdout.splitlines():
  kind,i,*t=l.split();i=int(i);t=list(map(int,t));d=R.setdefault(i,dict(index=i,diagonal=A[i][1],representative=A[i][0]['rep'],profiles=[]));
  if kind=='case':assert sum(t)==1<<18;d['image_extra_rank_histogram']=t;continue
  c,o,n,p0,q1,q2=t;d['profiles'].append(dict(image_dim=c+9,zero_rank=o,rankones=n,threshold=c+13-o,axes=[p0,q1,q2]))
 def order(q):return (q['image_dim']>10,q['threshold']<13,q['image_dim'],q['zero_rank'],q['rankones'])
 for i,d in R.items():
  d['profiles'].sort(key=order);q=d['profiles'][0];p0,q1,q2=q['axes'];r0=transp=lambda mat:mat
  def pU(u):return (u&63)^(p0 if u>>6&1 else 0)
  def pW(w):return (w&63)^(q1 if w>>6&1 else 0)^(q2 if w>>7&1 else 0)
  E=[xor(f(pU(1<<j),pW(w),6)for j,w in enumerate(rows(x,7,8))if w)for x in A[i][2]];B={}
  for y in core+E:add(B,y,0)
  O={};rank1=0
  for u,v in product(range(1,64),repeat=2):
   w=f(u,v,6)
   if in_span(B,w):add(O,w,0);rank1+=1
  assert len(B)==q['image_dim'] and len(O)==q['zero_rank'] and rank1==q['rankones'];d['best_compact_rows']=[hex(x)for x,p in B.values()];print(i,q,flush=True)
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),core=str(a.core),records=list(R.values()),elapsed=time.monotonic()-start,scope='Exhaust all retractions onto the fixed 6×6 core coordinates: independently six bits for one U direction and six for each of two W directions. Image rank equals core rank 9 plus the rank of the five projected extras modulo the core. Exact rank-one quotient fibers provide zero-span and rank-one stats. Best projections independently verified in ambient coordinates.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
