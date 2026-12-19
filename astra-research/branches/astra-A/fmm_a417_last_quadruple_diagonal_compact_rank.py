"""Project all diagonal threats to 6×6 pair space, dropping V-kernel costs first."""
from pathlib import Path
from itertools import product
import argparse,json,subprocess,time
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add,in_span
from fmm_a396_coset_packet_koszul import compact
from fmm_a414_Vquot_matrix_algebra_structure import span,cols,rows,basis,xor

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('core',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=80);p.add_argument('--per-case',type=int,default=14);p.add_argument('--transpose',action='store_true');p.add_argument('--six-flag',action='store_true');p.add_argument('--only',nargs='*',type=int);p.add_argument('--start',type=int,default=0);p.add_argument('--take',type=int,default=30);a=p.parse_args();start=time.monotonic();Z=json.loads(a.source.read_bytes());C=json.loads(a.core.read_bytes());assert C['projected_packet_rank']==18;B0=json.loads(Path(Z['source']).read_bytes());T=next(iter(read(Path(B0['source']))));S=[int(w,16)for w in B0['image_rows']];K=B0['raw_pivots'];old=B0['packet'];
 def comp(x,i):return sum(((x>>b)&1)<<k for k,b in enumerate(K[i]))
 def change(j,dim):
  W,X=compact([T[i][j]for i in old]);assert W==dim;B={}
  for x,y in zip((comp(T[i][j],j)for i in old),X):
   flag=add(B,x,y)
   if flag is not None:assert flag==0
  assert len(B)==dim
  def ax(x):
   y=0
   while x:
    w,z=B[(x&-x).bit_length()-1];x^=w;y^=z
   return y
  return ax
 UU=change(0,7);WW=change(2,8);Ub=C['core_U'];Wb=C['core_W'];U=dict(zip(span(Ub+[C['fixed_kill_direction_u']]),range(128)));W=dict(zip(span(Wb+C['fixed_kill_direction_w']),range(256)));assert len(U)==128 and len(W)==256
 P=[U[UU(1<<j)]&63 for j in range(7)];Q=[W[WW(1<<j)]&63 for j in range(8)]
 def f(u,w):return sum(w<<(6*i)for i in pos(u)) if not a.transpose else sum(u<<(6*i)for i in pos(w))
 N=[f(u,w)for u in P for w in Q];D=[xor(N[j]for j in pos(v))for v in S];
 q0,q1=map(lambda x0:W[WW(comp(x0,2))]&63,(0x20,0x1000));v0,v1=map(lambda s:comp(T[s][1],1),(302,300));
 base=json.loads(Path(C['source']).read_bytes());s0=[int(x,16)for x in base['max_core_cases'][0]['ambient_slice_basis']];
 def project_c(x):return xor(f(U[1<<i]&63,W[1<<j]&63)for i,j in (divmod(k,8)for k in pos(x)))
 core=[project_c(x)for x in s0];assert len(basis(core))==9
 R=[];H=[(r,p[1]//128)for r in Z['unclosed_representatives']for p in r['orbit']if p[0]==2 and p[1]//128==p[1]%128];G={}
 for r,x in H:G.setdefault(tuple(r['rep']),(r,x))
 assert len(G)==20
 for idx,(r,x)in enumerate(list(G.values())[a.start:a.start+a.take],a.start):
  if a.only is not None and idx not in a.only:continue
  u=U[UU(x)]&63;Y=[d^(f(u,q0)if v0>>i&1 else 0)^(f(u,q1)if v1>>i&1 else 0)for i,d in enumerate(D)];B={}
  for y in Y:add(B,y,0)
  assert all(in_span(B,x)for x in core);k=len(B);rows0=[x for x,c in B.values()];loss=14-k;assert k>=9;rank_one=0;O={}
  for u0,v in product(range(1,64),repeat=2):
   w=f(u0,v)
   if in_span(B,w):add(O,w,0);rank_one+=1
  e=dict(index=idx,representative=r['rep'],diagonal=x,projected_V=k,drop=loss,rank_one_inside=rank_one,zero_span=len(O),required_lift=k+4-len(O),covered=k<=10,search='core-only'if k<=10 else 'incomplete')
  if k>10 and k+4-len(O)>=(11 if a.six_flag else 13):
   left=min(a.per_case,a.seconds-(time.monotonic()-start));
   if left<3:break
   stem=a.out.with_name(a.out.stem+f'-{idx:02}');inp=stem.with_suffix('.txt');
   with inp.open('x')as fp:print(6,6,k,0,file=fp);print(*rows0,file=fp)
   exe='tmp/fmm_a418_packet19_six_point_three_flag'if a.six_flag else ('tmp/fmm_a375_packet19_repeated_point_forces_rank8_flags'if not a.transpose else 'tmp/fmm_a365_packet19_low_rank_triple_factorization_flags');
   with inp.open()as fp:Y0=subprocess.run([exe,str(left)],stdin=fp,capture_output=True,text=True,timeout=left+5,check=True)
   l=stem.with_suffix('.log');l.open('x').write(Y0.stdout+Y0.stderr);J=Y0.stdout.splitlines();win=any(x.startswith('WIN ')for x in J);done=bool(J and J[-1].startswith('DONE 1 1 1 '))and not win;e.update(search='exact-no-shorter'if done else 'compact-witness'if win else 'incomplete',covered=done,log=str(l),end=J[-1]if J else '')
  R.append(e);print(e,flush=True)
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),core=str(a.core),transpose=a.transpose,records=R,checked=sum(r['covered']for r in R),scope='The projected slice matrix span has dimension k. Delete 14−k terms along the V directions of the projection kernel (arbitrary decomposition factors independent modulo surviving V), then apply U/W projections. The latter annihilate those kernel slices independent of what the V elimination did. For k≤10, known rank15 of the retained core suffices; otherwise exact no-rank-(k+4) in compact 6×6 pair space proves original rank ≥(14−k)+(k+5)=19. A compact witness is not a viable original shortcut.'),f,indent=2);f.write('\n')
if __name__=='__main__':main()
