#!/usr/bin/env python3
"""Exact alternating semicontinuity bound + upper line filtration for h²(D component)."""
from F754_width6_HOMOGENEOUS_SEMICONTINUITY_SCOUT import h3,prodh,ell,line
import json

def pair(h):return h[0]-h[1]
def scout(n):
    hits=[];nex=0;worst=None
    for p in range(n+1):
      for q in range(p+1):
        l=(p,q,0)
        for k in range(-n-8,n+9):
          hp=h3(l,k); hq=prodh(l,k,1);hf=prodh(l,k,2)
          gl=18*(pair(hq)-pair(hp)-max(0,hp[2]-hq[2]))
          z=ell(l,k,k-3)
          sl=4*pair(hf)+8*pair(hq)+z[0]-z[1]
          dl=sl-gl;nex+=1
          if worst is None or dl>worst[0]:worst=[dl,l,k,gl,sl,hp,hq,hf,z]
          if dl>0:hits.append([dl,l,k,gl,sl,hp,hq,hf,z])
    return {'max_partition':n,'cells':nex,'closed_by_special_truncated_lower_gt_generic_upper':len(hits),'best_row':worst,'hits':hits[:100]}
if __name__=='__main__':print(json.dumps(scout(35),indent=2))
