"""Run exact rank-18 exclusions only on the remaining common-shift orbits."""
from pathlib import Path
import argparse,json,subprocess,time

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=95);p.add_argument('--per-case',type=int,default=24);p.add_argument('--start',type=int,default=0);p.add_argument('--take',type=int,default=140);a=p.parse_args();start=time.monotonic();Z=json.loads(a.source.read_bytes());A=[(r,[p for p in r['orbit']if p[1]//128==p[1]%128 and p[0]==2])for r in Z['unclosed_representatives']];A=[(r,q)for r,q in A if q];assert len(A)==20 and sum(map(lambda q:len(q[1]),A))==126;R=[]
 for it,(r,Q) in enumerate(A[a.start:a.start+a.take],a.start):
  left=min(a.per_case,a.seconds-(time.monotonic()-start));
  if left<3:break
  stem=a.out.with_name(a.out.stem+f'-{it:02}');inp=stem.with_suffix('.txt');
  with inp.open('x')as f:print(7,8,14,0,file=f);print(*(int(w,16)for w in r['rows']),file=f)
  with inp.open()as f:s=subprocess.run(['tmp/fmm_a375_packet19_repeated_point_forces_rank8_flags',str(left)],stdin=f,capture_output=True,text=True,timeout=left+5,check=True)
  l=stem.with_suffix('.log');l.open('x').write(s.stdout+s.stderr);L=s.stdout.splitlines();win=any(x.startswith('WIN ')for x in L);done=bool(L and L[-1].startswith('DONE 1 1 1 '))and not win;R.append(dict(index=it,representative=r['rep'],case_count=len(Q),covered=done,diagonal_cases=Q,win=win,log=str(l),end=L[-1]if L else ''));
  print(R[-1],flush=True)
  if win:break
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),records=R,checked=sum(r['covered']for r in R),covered_cases=sum(r['case_count']for r in R if r['covered']),total_new_classes=len(A),scope='Only diagonal x=x in directional family 2 is needed after A415. Other images within the same A411 orbit are allowed as representatives; all orbit links were checked against raw slice matrices. Any rank-18 witness is only a surviving necessary condition, not yet a rank-22 quadruple replacement.'),f,indent=2);f.write('\n')
if __name__=='__main__':main()
