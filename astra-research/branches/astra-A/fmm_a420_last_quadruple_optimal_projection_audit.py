"""Exact rank certificates for the selected optimized 6×6 diagonal projections."""
from pathlib import Path
import argparse,json,subprocess,time
from fmm_a384_dyad_dictionary_bruteforce_audit import pos,add,in_span

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=76);p.add_argument('--per-case',type=int,default=22);p.add_argument('--transpose',action='store_true');p.add_argument('--fast-transpose',action='store_true');p.add_argument('--only',nargs='*',type=int);a=p.parse_args();start=time.monotonic();Z=json.loads(a.source.read_bytes());R=[]
 for rec in Z['records']:
  i=rec['index'];
  if a.only is not None and i not in a.only:continue
  Q=rec['profiles'][0];r=Q['image_dim'];A=[int(x,16)for x in rec['best_compact_rows']];assert len(A)==r;B={}
  if a.transpose:A=[sum(1<<((j%6)*6+j//6)for j in pos(x))for x in A]
  for x in A:add(B,x,0)
  assert len(B)==r;status='core-only'if r<=10 else 'incomplete';log=None;end='';
  if r>10:
   assert Q['threshold']>=13
   left=min(a.per_case,a.seconds-(time.monotonic()-start));
   if left<3:break
   stem=a.out.with_name(a.out.stem+f'-{i:02}');inp=stem.with_suffix('.txt');
   with inp.open('x')as fp:print(6,6,r,0,file=fp);print(*A,file=fp)
   exe='tmp/fmm_a375_packet19_repeated_point_forces_rank8_flags'if not a.transpose or a.fast_transpose else 'tmp/fmm_a365_packet19_low_rank_triple_factorization_flags';
   with inp.open()as fp:Y=subprocess.run([exe,str(left)],stdin=fp,capture_output=True,text=True,timeout=left+5,check=True)
   l=stem.with_suffix('.log');l.open('x').write(Y.stdout+Y.stderr);L=Y.stdout.splitlines();win=any(x.startswith('WIN ')for x in L);done=bool(L and L[-1].startswith('DONE 1 1 1 '))and not win;status='exact-no-shorter'if done else 'compact-witness'if win else 'incomplete';log=str(l);end=L[-1]if L else ''
  d=dict(index=i,diagonal=rec['diagonal'],representative=rec['representative'],projection=Q,search=status,covered=status in {'core-only','exact-no-shorter'},log=log,end=end);R.append(d);print(d,flush=True)
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),transpose=a.transpose,records=R,checked=sum(r['covered']for r in R),scope='For a quotient of slice dimension k, V elimination removes 14−k products before applying the fixed U,W projection. Rank≥k+5 of that quotient proves rank≥19 of the original diagonal. For k=10 the explicit rank-15 retained core suffices. For k=12 a complete 6×6 rank-16 exclusion proves ≥17. Negative compact quotient flags accepted only when complete.'),f,indent=2);f.write('\n')
if __name__=='__main__':main()
