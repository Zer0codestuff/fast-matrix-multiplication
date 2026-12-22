#!/usr/bin/env python3
"""Term vanishing at a one-corner mask of the all-char primary width4/r13 tape."""
from F757_verify_width6_geometric_upper19 import *
from pathlib import Path
src=Path('../astra-C/fmm_C982_F747_koszul_upper_replay.py').read_text()
loc={};exec(src[:src.index('cnt=0; rawneg=0')],loc)
X13=fromoutputs(loc['As'],loc['Bs'],loc['Cs'])
def scout(X):
 for q in (0,2):
  for key in sorted({i for t in X for i,e in t[q]}):
   killed=[]
   for ix,t in enumerate(X):
    u=list(t);u[q]={(i,e):v for (i,e),v in u[q].items() if i!=key}
    if not u[q] or sum(min(e for i,e in F) for F in u)>0:killed.append(ix+1)
   print(q,key,killed)
if __name__=='__main__':scout(X13)
