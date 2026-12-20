"""Measure exact group-factor support overlap of full fixed-A and grouped A-moving charts."""
from collections import defaultdict,Counter
from itertools import product,combinations
from pathlib import Path
import json,time,sys
from flint import fmpq,fmpq_poly,fmpq_mpoly_ctx
from F242_grouped_A_moving_exact_curves import prepare
from F175_r45_independent_receiver_atlas import p

def run(lift,fixed,moving):
  tt=time.perf_counter();J,q,T,d,G,ig,Sc,base,H,V,JC,size=prepare(lift,65521);A,B,C=d;n=len(T);off=B+C
  J0=json.loads(Path(fixed).read_text())['records'][-1];F=J0['surfaces'][0];dim=len(J0['ids'])
  ctx=fmpq_mpoly_ctx.get(tuple(f'x{i+1}'for i in range(dim)));den=ctx.from_dict({tuple(k):fmpq(w)for k,w in F['denominator']})
  P=[ctx.from_dict({tuple(k):fmpq(w)for k,w in U})for U in F['numerators']]
  T0=json.loads(Path(moving).read_text())
  old=[]
  for g in G:
     U={}
     for b,c in product(range(B),range(C)):
        v=sum(Sc[i]*T[i][1].entries()[b]*T[i][2].entries()[c]for i in g)
        if v:U[b,c]=v
     old.append(U)
  JF=[]
  for g,L in enumerate(G):
     U=defaultdict(lambda:ctx.constant(0))
     for i in L:
        X=[(a,v)for a in range(B)if(v:=P[i*off+a])]
        Y=[(b,v)for b in range(C)if(v:=P[i*off+B+b])]
        for (a,x),(b,y) in product(X,Y):U[a,b]+=Sc[i]*x*y
     Z={(a,b):z-old[g].get((a,b),0)*den*den for (a,b),z in U.items()};Z={k:z for k,z in Z.items()if z}
     if Z:JF.append(g)
  R=[]
  for Z in T0['records']:
    if not Z.get('exact_curve'):continue
    D=fmpq_poly([fmpq(w)for w in Z['denominator']]);N0=[]
    for L in Z['numerators']:
       V0=[fmpq(0)]*(max([i for i,w in L]+[-1])+1)
       for i,w in L:V0[i]=fmpq(w)
       N0.append(fmpq_poly(V0))
    GG=[];BB=[]
    for g,L in enumerate(G):
      a=N0[g*A:(g+1)*A];a0=[u[0]for u in a]
      b=next(i for i,w in enumerate(a0)if w)
      prop=all(X*a0[b]==a[b]*v for X,v in zip(a,a0,strict=True))
      if not prop:GG.append(g)
      U=defaultdict(fmpq_poly)
      for i in L:
         X=[(p,v) for p in range(B)if(v:=N0[size+off*i+p])]
         Y=[(q,v) for q in range(C)if(v:=N0[size+off*i+B+q])]
         for (a,x),(b,y) in product(X,Y):U[a,b]+=Sc[i]*x*y
      if any(U0!=old[g].get((a,b),0)*D*D for (a,b),U0 in U.items()):BB.append(g)
    a=dict(tangent_id=Z['tangent_id'],projective_A_moving_groups=GG,dyad_moving_groups=BB,fixed_chart_dyad_support=JF,overlap_with_moving_A=sorted(set(JF)&set(GG)),overlap_dyads=sorted(set(JF)&set(BB)))
    R.append(a);print(a,flush=True)
  (p/'F257-FIXED-AND-A-MOVING-GROUP-TENSOR-SUPPORTS.json').write_text(json.dumps(dict(records=R,source=J['source'],seconds=time.perf_counter()-tt,scope='Group-by-group exact polynomial support comparison; overlaps of moving A and fixed-A moving dyads obstruct the naive affine addition, not general simultaneous composition.'),indent=2)+chr(10))
if __name__=='__main__':run(sys.argv[1],sys.argv[2],sys.argv[3])
