"""Independent direct F3 Segre incidence replay (no rank-two collisions in W)."""
from pathlib import Path
import subprocess,json
from fmm_a2013_KW_small_residue_ternary_collisions import data

def main():
 R=[]
 cp=Path('FMM-A2013-KW-small-residue-ternary-collisions-result.json')
 initial={tuple(x['I']):x['profile']for x in json.loads(cp.read_text())}
 for I,d,V in data():
  # use reverse row AND column coordinates to vary the elimination chart
  rows=[sum((z%3==v)<<(i*d[2]+j)for i,row in enumerate(reversed(X))for j,z in enumerate(reversed(row)))
        for X in reversed(V)for v in (1,2)]
  s=' '.join(map(str,(*d,*rows)))+'\n'
  P=subprocess.run(['./fmm_a2014_KW_small_residue_ternary_direct'],input=s,text=True,capture_output=True,check=True)
  head,*stats=P.stdout.splitlines()
  K='dyads native_rankone_rays native_span_rank nonzero_rays productive_rays max_flag_rank plane_count max_plane_rank eligible_planes win'.split()
  p=dict(zip(K,map(int,head.split()),strict=True))
  assert all(p[k]==initial[tuple(I)][k]for k in p.keys()&initial[tuple(I)].keys())
  hist={}
  for k,a,b in (z.split()for z in stats):hist.setdefault(k,{})[int(a)]=int(b)
  R.append(dict(I=I,shape=d,profile=p,histograms=hist));print(R[-1],flush=True)
 with Path('FMM-A2014-KW-small-residue-ternary-direct-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
