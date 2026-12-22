"""Exact optimistic union frontier; relaxes independent matrix-mode kernels
but never double-counts the death of any given rank-one multiplication."""
import json,itertools as it,subprocess
from pathlib import Path
from fmm_a1978_D1041_8_to_6_coordinate_frontier import load
from fmm_a1982_rational_restriction_pairing_bound import prep
def main():
 P=Path('../astra-D')
 D=[('D1041',load())]+[(tag,json.loads(P.joinpath(name).read_text())['term_factors'])for tag,name in
     (('D1046','verify-D1046-DPS48-all-ring-336-Eisenstein.json'),('D1047','verify-D1047-DPS48-all-ring-rank336-small-inner-gauges.json'))]
 allH=[];F0=None
 target=147
 for tag,F in D:
  V=[prep(F,h)for h in range(3)]
  if F0==V:
   allH.append(dict(tag=tag,identical_binary_data_to='D1041'))
   continue
  if F0 is None:F0=V
  thresholds=[target-56-63,target-56-63,target-56-56]
  text=''.join(str(len(U))+' '+str(t)+'\n'+''.join(' '.join(map(str,v))+'\n'for v in U)for U,t in zip(V,thresholds))
  P0=subprocess.run(['./fmm_a1983_rational_projection_union_frontier'],input=text,check=True,capture_output=True,text=True)
  W=iter(P0.stdout.splitlines());C=[];meta=[]
  for t in thresholds:
   vmax,accepted,masks=map(int,next(W).split());meta.append([t,vmax,accepted,masks])
   U=[]
   for _ in range(masks):
    vals=list(map(int,next(W).split()));assert len(vals)==6
    v=sum(q<<(64*j)for j,q in enumerate(vals));assert v.bit_count()>=t
    U.append(v)
   C.append(sorted(U,key=int.bit_count,reverse=True))
  assert next(W,None)is None
  B,C0,D0=sorted(C,key=len)
  print(tag,meta,flush=True)
  best=target-1;candidate=[]
  visits=0
  for x in B:
   if x.bit_count()+C0[0].bit_count()+D0[0].bit_count()<=best:break
   for y in C0:
    if x.bit_count()+y.bit_count()+D0[0].bit_count()<=best:break
    z=x|y
    if z.bit_count()+D0[0].bit_count()<=best:continue
    for w in D0:
     if z.bit_count()+w.bit_count()<=best:break
     q=(z|w).bit_count();visits+=1
     if q>best:best=q;candidate=[x,y,w]
  print(tag,'maximum union cap',best,'survivors',len(F)-best,'tests',visits,flush=True)
  allH.append(dict(tag=tag,target=target,meta=meta,masks=[[hex(m)for m in x]for x in C],tested=visits,upper_dead=best,
                   survivors_lower=len(F)-best,candidate=[hex(z)for z in candidate]))
 with Path('FMM-A1983-rational-projection-union-frontier-result.json').open('x')as file:json.dump(allH,file,indent=2)
if __name__=='__main__':main()
