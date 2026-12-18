"""Measure the residue gap of the exact matrix-multiplication contraction space."""
from fmm_a45_saturated_fibers import *

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('out',type=Path)
  a=p.parse_args();sh,T=data(a.input)
  V=[[primitive(t[k])[0] for t in T] for k in range(3)];R=[]
  for k in range(3):
     i,j=(k+1)%3,(k+2)%3
     m,n,p=sh[k:]+sh[:k];ambient=n*p*p*m
     X=[tensor(x,y) for x,y in zip(V[i],V[j])]
     S,E,old,steps=saturation(X,ambient);L=BitBasis(ambient);slices=[]
     for r in range(m):
       for s in range(n):
          t=packd({(s*p+q)*(p*m)+q*m+r:1 for q in range(p)})
          assert E.reduce(t)[0]==(0,0)
          if L.insert(old.reduce(t)[0])[0]:slices.append([r,s])
     R.append(dict(mode=k,old_projection_mod3_rank=len(old.B),saturation_index_log3=len(steps),
                   saturated_mod3_span_rank=len(E.B),contraction_residue_rank_gap=len(L.B),witness_slice_indices=slices))
     print(R[-1],flush=True)
  ans=dict(format=sh,rank=len(T),results=R,
      scope='Every integer reparameterization in the same rational pair span must add this many independent primitive pair residues outside the original mod-3 span.')
  with a.out.open('x') as q:json.dump(ans,q,indent=2);q.write('\n')
if __name__=='__main__':main()
