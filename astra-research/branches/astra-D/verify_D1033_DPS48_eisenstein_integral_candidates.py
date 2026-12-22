#!/usr/bin/env python3
"""Check, normalize, and replay actual Eisenstein-integer rank48 tapes."""
from pathlib import Path
from fractions import Fraction as Q
import json,hashlib
from itertools import product
from math import lcm
from collections import Counter

def mul(A,B):
 a,b=A;c,d=B
 return a*c-b*d,a*d+b*c-b*d
def sub(A,B):return A[0]-B[0],A[1]-B[1]
def add(A,B):return A[0]+B[0],A[1]+B[1]
def norm(A):a,b=A;return a*a-a*b+b*b
def div(A,B):
 x,y=B
 d=norm(B);a,b=mul(A,(x-y,-y))
 return Q(a,d),Q(b,d)
def g(A,B):
 while B!=(0,0):
  a,b=div(A,B)
  R=sub(A,mul((round(a),round(b)),B))
  assert norm(R)<norm(B)
  A,B=B,R
 return A
def primitive(V):
 W=[]
 for L in V:
    if not L:a,b=Q(0),Q(0)
    elif len(L)==1:a,b=Q(L[0]),Q(0)
    else:b,a=map(Q,L)
    W.append((a,b))
 D=lcm(*(q.denominator for v in W for q in v))
 W=[(int(a*D),int(b*D))for a,b in W]
 H=(0,0)
 for A in W:
    H=g(H,A)
    if norm(H)==1:break
 assert H!=(0,0)
 Z=[div(A,H)for A in W]
 assert all(q.denominator==1 for A in Z for q in A)
 return (Q(H[0],D),Q(H[1],D)),[[int(a),int(b)]for a,b in Z]
def rows():
 with open('scout-D1032-DPS48-five-palette-Qzeta3-integral-lift.json')as f:
   U=[]
   for L in f:
    if L=='  {\n':U=[L]
    elif U:
      U.append(L.rstrip(',\n')+'\n' if L in ('  },\n','  }\n')else L)
      if L in ('  },\n','  }\n'):
         D=json.loads(''.join(U));U=[]
         if 'gauged_factors'in D:yield D
def exact(K):
 out=[(0,0)]*4096;E=[(0,0)]*4096
 for A,B,C in K:
  for i,j,k in product([i for i in range(16)if any(A[i])],[j for j in range(16)if any(B[j])],[k for k in range(16)if any(C[k])]):
   h=256*i+16*j+k;out[h]=add(out[h],mul(mul(A[i],B[j]),C[k]))
  assert all(any(any(v) for v in U) for U in (A,B,C))
 for i,j,k in product(range(4),repeat=3):
    E[256*(4*i+j)+16*(4*j+k)+4*k+i]=(1,0)
 assert out==E
def main():
 D=[];wins=0;bad=Counter();top=None
 for n,X in enumerate(rows(),1):
   K=[];ds=[]
   for U in X['gauged_factors']:
    m=[primitive(V)for V in U]
    S=mul(m[0][0],mul(m[1][0],m[2][0]))
    ds.extend(s.denominator for s in S)
    K.append([[list(map(int,mul(S,(a,b))))for a,b in m[0][1]],m[1][1],m[2][1]])
   d=lcm(*ds);bad[d]+=1
   if d==1:
    wins+=1;h=max(norm(v)for U in K for V in U for v in V)
    nonzero=sum(any(v)for U in K for V in U for v in V)
    if top is None or (h,nonzero)<top:
      top=(h,nonzero);exact(K)
      O=dict(ring='Z[w]/(w^2+w+1)',palettes=X['palettes'],term_count=48,nonzero_coefficients=nonzero,
        maximum_coefficient_norm=h,all_4096_exact=True,all_48_terms_nonzero=True,
        slot_factors=K)
      f=Path('verify-D1033-DPS48-global-Eisenstein48-exact.json')
      b=json.dumps(O,separators=(',',':'))+'\n';f.write_text(b)
      print('GLOBAL EISENSTEIN48 EXACT',n,top,hashlib.sha256(b.encode()).hexdigest(),X['palettes'],flush=True)
   if n%100==0:print('checked',n,'wins',wins,'best',top,'hist',bad.most_common(7),flush=True)
 print('final',n,wins,top,bad,flush=True)
if __name__=='__main__':main()
