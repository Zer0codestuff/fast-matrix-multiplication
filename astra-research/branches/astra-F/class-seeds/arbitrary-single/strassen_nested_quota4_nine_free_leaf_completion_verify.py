#!/usr/bin/env python3
"""Independent exhaustive 4x4/unknown 2x2 block minimum-rank theorem replay."""
def rank(R):
 B={}
 for r in R:
  while r:
   i=r.bit_length()-1
   if i not in B:B[i]=r;break
   r^=B[i]
 return len(B)
checks=0
for tag in range(1<<12):
 x,y=[(tag>>(2*j)&3)<<2 for j in range(2)]
 z,w=[tag>>(4+4*j)&15 for j in range(2)]
 formula=rank((z,w))+rank((x,y,z&12,w&12))-rank((z&12,w&12))
 actual=min(rank((x^a,y^b,z,w)) for a in range(4) for b in range(4))
 assert formula==actual;checks+=1
print('all',checks,'known binary matrix patches; all 16 completions each; exact')
