"""Amalgamate intersecting projected substitution charts into one full quotient."""
from pathlib import Path
from itertools import product,combinations,permutations
from fractions import Fraction
from sympy import symbols,Poly,groebner,Matrix,QQ
import argparse,sys,math,json,numpy as np
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--max-groups',type=int,default=5);P.add_argument('--only',default='*')
a=P.parse_args()
sys.argv=[__file__,'--source','C-FMM-255-Ballard-nine-Koszul-survivors.json','--out',a.out,'--max-dim','7']
from fmm_Ballard_eight_uniform import make,matrix,cases,charts,mrank,axpy
sys.argv=[__file__,'--out',a.out,'--cases','0','--candidates','unused']
from fmm_Ballard_split_reallocation_unit import solve
S=json.loads(Path('C-FMM-376-Ballard-nine-verified-coverage.json').read_text())
N=json.loads(Path('C-FMM-267-Ballard-nine-uniform.json').read_text())
R0=json.loads(Path('C-FMM-346-Ballard-nine-residual-enhanced.json').read_text())
R1=json.loads(Path('C-FMM-349-Ballard-nine-residual-radical.json').read_text())
helper=Path('fmm_Ballard_nine_residual_radical.py').read_text().split('def compute(')[1].split('for ix,Z in X[:')[0]
exec('def compute('+helper)
def compute3(R,defect,pivs,maxdeg):
    if defect<3:return compute(R,defect,pivs,maxdeg)
    rem=[i for i,b in enumerate(R) if b];out={}
    perms=list((s,1-2*(sum(s[i]>s[j] for i,j in combinations(range(3),2))%2)) for s in permutations(range(3)))
    for I in combinations(rem,3):
       D=[R[i] for i in I]
       cols=sorted(set().union(*[set(q) for q in D]))
       for J in combinations(cols,3):
          z={}
          if sum(any(j in q for q in D) for j in J)<3:continue
          for p,sg in perms:
             w=[q.get(J[p[i]],{}) for i,q in enumerate(D)]
             if not all(w):continue
             tt=axpy({},w[0],w[1])
             zz=axpy({},tt,w[2])
             for e,x in zz.items():
                a=z.get(e,0)+sg*x
                if a:z[e]=a
                else:z.pop(e,None)
          if not z or max(map(sum,z))>maxdeg:continue
          h=z[max(z)];f=tuple(sorted((p,w/h) for p,w in z.items()))
          if f not in out:out[f]=[list(I)+list(J),str(h)]
          if len(out)>=350:return out
    return out
def get_second(H,goal):
    from sympy import Matrix
    for m in range(3):
      Q=[]
      T=np.moveaxis(H,[0,1,2],[(i-m)%3 for i in range(3)])
      for j in range(3):
          q=T.shape[j];R0=np.moveaxis(T,j,0).reshape(q,-1)
          E=Matrix(R0.tolist());ids=list(E.T.rref()[1]);Q.append(ids)
          if len(ids)>goal:return dict(kind='flattening',mode=m,index=j,shape=T.shape,rank=len(ids),projected_ids=ids)
      T=T[np.ix_(*Q)];A=T.shape[0]
      for k,d,p in [(k,d,p) for k in (0,1,2,3) for d in range(2,A-k+1) for p in range(d) if abs(2*p-d+1)<=2]:
        limit=(goal-k)*math.comb(d-1,p)+1
        cand=[]
        for K,V in charts(A,k,d):
          if mrank(matrix(T,K,V,True,p))>=limit:cand.append((len(K),-int(np.sum(T[list(V)]!=0)),K,V))
        for _,_,K,V in sorted(cand)[:12]:
          rec,n,*_=solve(*matrix(T,K,V,False,p),seed=355,limit=limit,method=1)
          if n>=limit:return dict(kind='Koszul',mode=m,K=K,V=V,p=p,rank=n,threshold=limit,concise=Q,ops=rec)
    return None

def global_case(ix):
    ids,goal=cases[int(ix)]
    assert list(ids)==S['case_ids'][ix]
    caps=N[ix]; prelim=R0.get(ix,[])+R1.get(ix,[])
    order={}
    for rr in caps:
      if rr['k']==0:continue
      key=(rr['mode'],rr['kind'],tuple(rr['K']))
      order[key]=min(order.get(key,100),rr['limit']-rr['pivots'])
    for rr in prelim:
      key=(rr['mode'],rr['kind'],tuple(rr['chart']))
      order[key]=min(order.get(key,100),rr['span_deficit']-(1 if 'unit_certificate'in rr else 0))
    O=[]
    for (m,j,K),score in sorted(order.items(),key=lambda z:(z[1],len(z[0][-1]),z[0]))[:a.max_groups]:
      T,B=make(ids,m,j); A=T.shape[0]; V0=[i for i in range(A) if i not in K];dp=len(K)
      x=symbols('a:'+str(len(V0)*dp));global_eq={};projs=[]
      for d,p in [(d,p) for d in range(2,len(V0)+1) for p in range(d) if abs(2*p-d+1)<=2]:
       if len(V0)<d: continue
       limit=(goal-dp)*math.comb(d-1,p)+1
       for V in combinations(V0,d):
        if mrank(matrix(T,K,V,True,p))<limit-3:continue
        cand=[solve(*matrix(T,K,V,False,p),seed=365+i,limit=limit,variant=i%3,method=1) for i in range(2)]
        ops,n,rr,cc,Z=max(cand,key=lambda q:q[1])
        if n>=limit:
            return O+[dict(ids=ids,mode=m,kind=j,basis=B,K=K,closed='direct_unit',charts=[dict(V=V,p=p,n=n,ops=ops,limit=limit)])]
        if n<limit-3:continue
        dim=len(V)*dp;y=[x[V0.index(v)*dp+t] for v in V for t in range(dp)]
        EE=compute3(rr,limit-n,ops,5)
        short=sorted(EE,key=lambda q:(max(sum(e) for e,_ in q),len(q),q))[:150]
        using={str(expr(e,y)):EE[e] for e in short}
        projs.append(dict(V=V,p=p,n=n,ops=ops,limit=limit,equations=using))
        for f in using:global_eq[f]=len(projs)-1
      if not global_eq:continue
      # Keep the easiest equations first, then increase to the full input if needed.
      ge=sorted(global_eq,key=lambda f:(Poly(f,*x).total_degree(),len(f),f))
      res=dict(ids=ids,mode=m,kind=j,basis=B,K=K,V0=V0,charts=projs)
      for maxeq in sorted({min(z,len(ge)) for z in [80,160,320,640]}):
         eqs=ge[:maxeq];G=groebner(eqs,*x,domain='QQ',order='grevlex')
         res.update(groebner=list(map(str,G)),equations=eqs)
         if list(G)==[1]:
            res['closed']='unit_global';break
         val=forced_values(list(G),x)
         if val is not None:
            v=[QQ(z) for z in val];den=math.lcm(*(z.denominator for z in v))
            W=np.asarray([int(den*z) for z in v],dtype=np.int64).reshape(len(V0),dp)
            H=den*T[V0]-np.einsum('ij,jbc->ibc',W,T[list(K)])
            q=get_second(H,goal-dp)
            res['values']=val;res['quotient_shape']=H.shape;res['second']=q
            if q:res['closed']='forced_global'
            break
      O.append(res)
      print(ix,(m,j,K),'charts',len(projs),'equations',len(global_eq),'forced',res.get('values'),'closed',res.get('closed'),flush=True)
      if 'closed'in res:return O
    return O
O={}
for ix in S['case_ids']:
 if a.only!='*' and ix not in a.only.split(','):continue
 O[ix]=global_case(ix)
 Path(a.out).write_text(json.dumps(O,indent=2,default=int))
 print('Done',ix,any('closed'in q for q in O[ix]),flush=True)
