#!/usr/bin/env python3
from pathlib import Path
import numpy as np
from itertools import product
src=Path('verify_D934_DPS48_six_palette_residual_support.py').read_text()
i=src.index(' A0=[];B0=[];Den=[]')
exec(src[:i].replace('def main():','def prepare():')+' return C\n')
def main():
 C=prepare()
 for a in range(3):
  cols={};rows={};edges=set()
  for i,(u,v) in enumerate(C[a]):
   x=normalized(tuple(q[0,0]for q in u));y=normalized(tuple(q[0,0]for q in v))
   cols.setdefault(x,u);rows.setdefault(y,v);edges.add((x,y))
  E=list(cols);F=list(rows)
  active0=[];activeQ=[];out=[]
  for i,j in product(range(8),repeat=2):
   g=sum(cols[E[i]]*rows[F[j]])
   e=(E[i],F[j])in edges
   if g[0,0]:active0.append((i,j))
   if g:activeQ.append((i,j))
   if e:out.append((i,j))
  print('axis',a,'paired',len(out),'active base',len(active0),'active generic',len(activeQ),'edges all?',activeQ==out, list(set(activeQ)-set(out)),flush=True)
  for j in range(8):print(','.join(str(i)for i in range(8)if(i,j)in out))
if __name__=='__main__':main()
