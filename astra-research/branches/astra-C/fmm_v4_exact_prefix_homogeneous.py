"""Exact completion check of both pure-zero equations for the 3-free prefix."""
from itertools import product,combinations
from pathlib import Path
import json
import sympy as sp
from fmm_v4_eight_gradezero_seed import seed,G
from fmm_v4_exact_prefix_pure import run,g,C

def check(Ms,W,J,fx,fy,Full,t=None):
    records=[];badminor=set();good=[]
    nz=[];ex=set();P=[]
    for s,M in zip(J,Ms):
        if M.is_zero_matrix: nz.append(False);P.append((None,None));continue
        idx=next((i,j) for i,j in product(range(2),repeat=2) if M[i,j]!=0)
        i,j=idx
        if t and M[i,j].has(t): ex.add(sp.factor(M[i,j]))
        nz.append(True);P.append((M[:,j],sp.simplify(M[i,:].T/M[i,j])))
    A=[sp.Matrix([u for q,u in enumerate(W[s][fx]) if G[fx,q]==0]) for s in J]
    B=[sp.Matrix([u for q,u in enumerate(W[s][fy]) if G[fy,q]==0]) for s in J]
    for k in range(2,len(J)+1):
      for S0 in combinations(range(len(J)),k):
       if sum(J[i] in Full for i in S0)<2:continue
       zeros=[i for i in S0 if not nz[i]]
       for ori in product((0,1),repeat=len(zeros)):
        K=[[],[]];n=[0,0]
        for i in S0:
         if nz[i]:
          K[0].append(sp.kronecker_product(B[i],P[i][0]));K[1].append(sp.kronecker_product(A[i],P[i][1]));n[0]+=1;n[1]+=1
        for i,f in zip(zeros,ori):
          for v in (sp.Matrix([1,0]),sp.Matrix([0,1])):
           K[f].append(sp.kronecker_product((B if f==0 else A)[i],v))
        works=True
        for f in (0,1):
         if not n[f]: continue
         M=sp.Matrix.hstack(*K[f])
         Z,R=M.rref()
         rank=len(R)
         for j in range(n[f]):
          if j not in R:continue
          row=R.index(j)
          if any(Z[row,z]!=0 for z in range(M.cols) if z not in R):continue
          works=False
          if t:
           Mr=M[:,R]; Rs=Mr.T.rref()[1]
           mi=sp.factor(Mr[list(Rs),:].det())
           badminor.add(sp.fraction(mi)[0])
          break
         if not works:break
        if works:good.append(([J[i] for i in S0],ori))
    return good, badminor|ex

def run_all(tau=1,grade=None,all_pivots=False):
    table=[]
    for e,pivot in product(((0,3),(1,2)),range(4) if all_pivots else (2,3)):
     O=run(e,pivot,tau); _,W,_=seed(e,pivot,tau)
     Full=set(range(4))-{pivot}
     for a,D in O.items():
      if grade is not None and a!=grade:continue
      if not D['possible']:
       table.append(dict(extra=e,pivot=pivot,grade=a,no_pure=True));continue
      j=C.index(a); f0=g(tuple(int(j==f) for f in range(3))).index(0)
      fx,fy=(f0+1)%3,(f0+2)%3
      t,u=D['param_symbolic']
      factors=sp.factor_list(D['det_symbolic'])[1]
      for F,_ in factors:
       sol=sp.solve(F,u)
       v=t; w=u
       if not sol:sol=sp.solve(F,t);v=u;w=t
       for value in sol:
        Ms=[M.subs(w,value) for M in D['models']]
        gener,exc=check(Ms,W,D['J'],fx,fy,Full,v)
        special={}
        for x in sorted(set().union(*(set(sp.solve(f,v)) for f in exc)),key=str):
         M1=[M.subs(v,x) for M in Ms]
         cand,_=check(M1,W,D['J'],fx,fy,Full)
         if cand:special[str(x)]=cand
        row=dict(extra=e,pivot=pivot,grade=a,branch=f'{w}={value}',generic=gener,special=special,exception_polys=sorted(map(str,exc)))
        print(row,flush=True)
        table.append(row)
    path='C-FMM-55-threefree-exact-homogeneous-result' if (tau==1 and grade is None) else f'C-FMM-55-slope-{tau}-a{grade}'
    Path(path+'.json').write_text(json.dumps(table,indent=2))
if __name__=="__main__":run_all()
