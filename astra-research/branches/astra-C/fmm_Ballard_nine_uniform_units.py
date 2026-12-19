"""Multiply elementary unimodular operations into the local Koszul rank certificate."""
from itertools import product,combinations
from fractions import Fraction
from pathlib import Path
import numpy as np
import json, random, argparse, sys
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--candidates',required=True)
P.add_argument('--cases',default='*');P.add_argument('--tries',type=int,default=5);P.add_argument('--source',required=True);P.add_argument('--max-dim',type=int,default=7)
P.add_argument('--method',type=int,default=0);P.add_argument('--batch',type=int,default=1)
a=P.parse_args()
sys.argv=[__file__,'--out',a.out,'--source',a.source,'--max-dim',str(a.max_dim)]
from fmm_Ballard_eight_uniform import matrix,axpy,cases,make
def combine(rows,cols,Z,method):
    best=None
    for side in 'rc':
      if side=='r':
        # Entries in a single column; left multiplication combines rows.
        nbrs=[{i:rows[i][j] for i in C} for j,C in enumerate(cols)]
        touched=[set(R) for R in rows]
      else:
        nbrs=rows;touched=cols
      for i,R in enumerate(nbrs):
        if len(R)<2:continue
        D={};Q={}
        for j,q in sorted(R.items()):
            q0={e:c for e,c in q.items() if e!=Z}
            if not q0:continue
            u=q0[max(q0)];key=tuple(sorted((e,c/u) for e,c in q0.items()))
            b=q.get(Z,0)/u
            if key in D and D[key][2]!=b:
                j0,u0,b0=D[key];f=u/u0
                bits=2 if f not in (1,-1) else 0
                v=(len(touched[j]|touched[j0])+bits,len(touched[j]&touched[j0]),bits)
                if best is None or v<best[0]:best=v,side,j,j0,f
            D[key]=(j,u,b)
            if method<1:continue
            # Constant-valued dependence between nonconstant column polynomials.
            w,comb=q.copy(),{j:Fraction(1)}
            while (l:=max((x for x in w if x!=Z),default=None)) is not None:
                if l not in Q:
                    d=w[l];Q[l]=({k:c/d for k,c in w.items()},{k:c/d for k,c in comb.items()});break
                f=w[l];u,cs=Q[l]
                for k,c in u.items():
                    v=w.get(k,0)-f*c
                    if v:w[k]=v
                    else:w.pop(k,None)
                for k,c in cs.items():
                    v=comb.get(k,0)-f*c
                    if v:comb[k]=v
                    else:comb.pop(k,None)
            else:
                if w and len(comb)>1:
                    js=set(comb)-{j};v=(sum(len(touched[k]) for k in comb),len(js),0)
                    if best is None or v<best[0]:
                        best=(v,side,j,tuple((k,-comb[k]/comb[j]) for k in sorted(js)),None)
    return best
def solve(rows,cols,Z,seed,limit,variant=0,method=0,cap=300000):
    rr=random.Random(seed);record=[];sz=0
    while sz<limit:
      B=None
      rvar=[sum(len(x)-(Z in x) for x in D.values()) for D in rows]
      cvar=[sum(len(rows[i][j])-(Z in rows[i][j]) for i in C) for j,C in enumerate(cols)]
      for i,R in enumerate(rows):
        if not R:continue
        for j,q in R.items():
          if not (len(q)==1 and Z in q):continue
          s=(len(R)-1)*(len(cols[j])-1);t=rvar[i]*cvar[j];u=len(R)+len(cols[j])
          h=(s,u,t) if variant==0 else ((t,s,u) if variant==1 else (s+t,u,t))
          key=(*h,rr.random())
          if B is None or key<B[0]:B=(key,i,j,q[Z])
      if B is None:
        op=combine(rows,cols,Z,method)
        if op is None:break
        _,which,dst,src,f=op
        if f is not None:src=((src,f),)
        for src0,f0 in src:
          fs={Z:f0}
          if which=='r':
            for j,M in list(rows[src0].items()):
                old=rows[dst].get(j,{})
                polys=axpy(old,fs,M)
                if polys:rows[dst][j]=polys;cols[j].add(dst)
                else:rows[dst].pop(j,None);cols[j].discard(dst)
          else:
            for i in list(cols[src0]):
                M=rows[i][src0];old=rows[i].get(dst,{})
                polys=axpy(old,fs,M)
                if polys:rows[i][dst]=polys;cols[dst].add(i)
                else:rows[i].pop(dst,None);cols[dst].discard(i)
          record.append((which,dst,src0,str(f0)))
        continue
      _,i,j,d=B
      record.append(('p',int(i),int(j),str(d)));sz+=1
      A=rows[i].copy();del A[j]
      for k in list(rows[i]):cols[k].remove(i)
      rows[i]={}
      W={k:{e:b/d for e,b in q.items()} for k,q in A.items()}
      for k in list(cols[j]):
        M=rows[k].pop(j)
        for l,B in W.items():
            old=rows[k].get(l,{})
            x=axpy(old,M,B)
            if x:
                rows[k][l]=x
                if not old:cols[l].add(k)
            elif old:
                del rows[k][l];cols[l].remove(k)
      cols[j]=set()
      if sum(len(q) for R in rows for q in R.values())>cap:break
    return record,sz,rows,cols,Z
def params(R):return [R[x] for x in ('mode','kind','p','K','V')]
def run():
  out={}
  inp=json.loads(Path(a.candidates).read_text())
  for ix in (list(inp) if a.cases=='*' else a.cases.split(',')):
    if any('certificate' in r for r in inp[ix]):continue
    out[ix]=[]
    ids,goal=cases[int(ix)]
    print('remaining case',ix,ids,flush=True)
    rec=sorted(inp[ix],key=lambda R:(-(R['pivots']/R['limit']),-R['pivots']))
    for i,R in enumerate(rec[:a.tries]):
      m,k,p,K,V=params(R)
      T,Q=make(ids,m,k)
      best=0
      for n in range(a.batch):
        ops,sz,*rest=solve(*matrix(T,K,V,False,p),seed=200+i*130+n,limit=R['limit'],variant=n%3,method=a.method)
        if sz<=best:continue
        best=sz
        w=R|dict(unit_pivots=sz,operations=len(ops)-sz)
        if sz==R['limit']:w.update(unit_certificate=ops,basis=Q)
        print(ix,{k:v for k,v in w.items() if k not in ('unit_certificate','basis')},flush=True)
        out[ix].append(w)
        Path(a.out).write_text(json.dumps(out,default=int,separators=(',',':')))
        if sz==R['limit']:break
      if best==R['limit']:break
if __name__=='__main__':run()
