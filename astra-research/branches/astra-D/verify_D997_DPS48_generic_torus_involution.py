#!/usr/bin/env python3
"""A nonconstant exact involutive symmetry on the full product incidence torus."""
from pathlib import Path
import numpy as np,json,hashlib
from verify_D948_DPS48_explicit_palette_torus import model,R,x,y
from verify_D873_DPS48_full_tangent import raw

def main():
 P=model()
 O=json.loads(Path('scout-D949-DPS48-generic-torus-symmetries.json').read_bytes())['symmetries']
 S=next(q for q in O if q['label'].endswith('-25.json'))
 p=S['paired_outer_permutation'];h=S['core_permutation']
 assert all(p[p[i]]==i for i in range(32))
 assert all(h[h[i-32]-32]==i and h[i-32]!=i for i in range(32,48))
 def lift(L):
  A=np.empty((4,4),object)
  for i,r in enumerate(L):
   for j,v in enumerate(r):A[i,j]=R.constant(v) if isinstance(v,int)else v
  return A
 D=x*y
 M=[lift([[0,0,0,1],[0,0,1,0],[0,D,0,0],[D,0,0,0]]),
    lift([[0,0,0,D],[0,0,-D,0],[0,-1,0,0],[1,0,0,0]]),
    lift([[0,D,0,0],[1,0,0,0],[0,0,0,D],[0,0,1,0]])]
 # First representative is scaled by xy, changing projective square by the square (xy)^2.
 for a,G in enumerate(M):
  assert all(f==(D if i==j else 0)for i,j,f in ((i,j,(G@G)[i,j])for i in range(4)for j in range(4)))
  W=P[a][-1]
  for i in range(32):
   A,B,d=W[i];U,V,e=W[p[i]]
   def vec(L):
    A=np.empty(4,object)
    for j,w in enumerate(L):A[j]=w
    return A
   A,B,U,V=[vec(L)for L in (A,B,U,V)]
   K=np.outer(G@A,B);L=np.outer(U,V@G)
   assert all(f*e==g*d for f,g in zip(K.flat,L.flat))
 O=dict(permutation=p,core_permutation_at_base=h,nontrivial_core_pairs=[(i,h[i-32])for i in range(32,48)if i<h[i-32]],
     each_projective_square='x_a*y_a',root_square_class_nontrivial_on_product_torus=True,
     exact_projector_twists=[[[str(v)for v in D]for D in C]for C in M],pairing_identities=3*32*16)
 f=Path('verify-D997-DPS48-generic-torus-involution.json');s=json.dumps(O,indent=2)+'\n';f.write_text(s)
 print(hashlib.sha256(s.encode()).hexdigest(),O['nontrivial_core_pairs'],flush=True)
if __name__=='__main__':main()
