"""Exact check of full one-defect incoming C cohorts, in Q(m)."""
from itertools import product
from pathlib import Path
import json
from E37_odd_shear_symbolic import coords,value,D,L
def run():
  n=0;out=[]
  # Check every role of the two gamma names, the anchor, L, synthetic D,
  # a generic selected label, and every second label's selected/unselected role.
  for S in ((3,),(3,6),(3,6,7)):
    U=[0,1,2,3,L,6,7,8,9];K=[]
    for j in S:
      K += [('edge',(i,j),k)for i in U if i!=j for k in (1,6)]
      K += [('edge',(i,j),k)for i in S if i!=j for k in (4,11)]
      K += [('column',(i,j),k)for i in U+[D]if i!=j for k in (2,5)]
      K += [('vert',(j,),k)for k in (1,2,4,5)]
      K += [('boundary',(j,),k)for k in (23,27)]
    for g in K:
      for rc in coords(2,U,S):
        a=value(2,rc,g,S);assert not a,(S,g,rc,a)
        n+=1
    out.append(dict(selected=S,tag_orbits=len(K),exact_coefficient_checks=n))
    print(out[-1],flush=True)
  Path(__file__).with_name('E51-single-defect-C-cohorts-QM.json').write_text(json.dumps(dict(total=n,fixtures=out),indent=2)+'\n')
if __name__=='__main__':run()
