"""Find fewer fractional products near the exact Q scheme; never confuse denominator and rank."""
from fmm_a26_integral_smith_basis import *
from glob import glob

def main():
  p=argparse.ArgumentParser()
  p.add_argument('out',type=Path);p.add_argument('inputs',nargs='+')
  p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
  start=time.monotonic();L=sorted({Path(q) for x in a.inputs for q in glob(x)})
  outcomes=[];top=None;best=None;seen=0
  for path in L:
     shape,T=data(path);R=count(T)
     val=(len(T)-R[1],sum(w for p,w in R.items() if p>=9),max(abs(x) for t in T for v in t for x in v))
     outcomes.append(dict(path=str(path),rank=len(T),denominators=R,score=[val[0],val[1],str(val[2])]))
     if top is None or val<top:top=val;best=path
     seen+=1
     if time.monotonic()-start>a.seconds:break
  report=dict(checked=seen,possible=len(L),best=str(best),score=[top[0],top[1],str(top[2])],rows=outcomes)
  with a.out.open('x') as q:json.dump(report,q,indent=2);q.write('\n')
  print(seen,top,best)
if __name__=='__main__':main()
