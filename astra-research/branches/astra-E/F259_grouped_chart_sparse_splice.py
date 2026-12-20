"""Exact rational gluing of grouped coordinate charts by anchored mixed-support deltas."""
from pathlib import Path
from itertools import product,combinations
from collections import defaultdict,Counter
from flint import fmpq,fmpq_mpoly_ctx
import json,time,sys
from F242_grouped_A_moving_exact_curves import prepare
from F175_r45_independent_receiver_atlas import p

def run(lift):
 tt=time.perf_counter();J,q,T,d,G,ig,Sc,base,H,V,JC,size=prepare(lift,65521);A,B,C=d;n=len(T);off=B+C;NN=len(JC)
 a=json.loads((p/'F228-C411-FULL-SEVEN-PARAMETER-EXACT-CHART.json').read_text());k0=next(r for r in reversed(a['records'])if r['surfaces']);ids=k0['ids']+[182]
 names=tuple(f'x{i+1}'for i in range(len(ids)));ctx=fmpq_mpoly_ctx.get(names);zero=ctx.constant(0);one=ctx.constant(1);P=ctx.gens();K=len(ids)
 def shrink(Q):
    a,b=Q
    if not a:return zero,one
    g=a.gcd(b);a,b=a//g,b//g
    c=b.to_dict().get((0,)*K,0)
    if c and c!=1:return a/c,b/c
    return a,b
 def add(X,Y,f=1):
    a,b=X;x,y=Y
    if not x:return X
    if not a:return f*x,y
    g=b.gcd(y);r=b//g;s=y//g
    return shrink((a*s+f*x*r,b*s))
 def math0(A,v0):
    F={};X=A.to_dict()
    for b,w in X.items():
      if not any(b[i] for i in v0):F[b]=w
    return ctx.from_dict(F)
 def eval0(A,S):
    R=math0(A[0],S),math0(A[1],S);assert R[1]
    return shrink(R)
 def inp(rec,rids,fixed=False):
    def make(x):
       b,c=x[:-1],x[-1]
       if len(b)==1 and isinstance(b[0],list): b=b[0]
       w=[0]*K
       # rids correspond to parameter IDs, not exponents.
       w=[int(b[rids.index(r)])if r in rids else 0 for r in ids]
       return tuple(w),fmpq(c)
    def cv(a):return ctx.from_dict(dict(make(b)for b in a))
    h=cv(rec['denominator']);N=[shrink((cv(x),h))for x in rec['numerators']]
    if fixed:N=[(ctx.constant(x),one)for x in base[:size]]+N
    assert len(N)==NN
    return N
 scriptbase=inp(k0['surfaces'][0],ids[:-1],True)
 edges=[]
 for r in json.loads((p/'F251-C411-A-MOVER-182-JOINT-MULTIVAR-CHARTS.json').read_text())['records']:
    if r['surfaces']: edges.append((set(r['ids'][:-1]),inp(r['surfaces'][0],r['ids'])))
 for r in json.loads((p/'F248-C411-GROUPED-A-MOVER-182-JOINT-BIVARIATE-ATLAS.json').read_text())['records']:
    if r['exact'] and not any(set(r['axes'][:-1])<=s for s,g in edges):edges.append((set(r['axes'][:-1]),inp(r,r['axes'])))
 print('loaded',ids,[s for s,A0 in edges],time.perf_counter()-tt,flush=True)
 V0=scriptbase.copy()
 for ct in range(1,len(edges)+1):
   for ee in combinations(edges,ct):
      S=set.intersection(*(s for s,x in ee));A0=ee[0][1]
      V=[add(x,eval0(x,[K-1]),-1)for x in A0]
      kill=[j for j,t in enumerate(ids[:-1])if t not in S]
      V=[eval0(x,kill)for x in V]
      V0=[add(x,y,(-1)**(ct+1))for x,y in zip(V0,V,strict=True)]
 if '--scout' in sys.argv:
   from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod
   pr=65521;mod=lambda w:rational_mod(w,pr)
   raw=[[[(e,mod(w))for e,w in Z.to_dict().items()]for Z in L]for L in V0]
   want={((i*q[1]+j)*B+j*q[2]+k)*C+k*q[0]+i for i,j,k in product(*map(range,q))}
   bad=[];tests=[]
   for ct in range(1,len(ids)):
     for S in combinations(range(K-1),ct):
       if any(set(U)<=set(S)for U in bad):continue
       for trial in range(2):
         vals=[(i+5 if i in S or i==K-1 else 0)+((2*i+1)*trial if i in S or i==K-1 else 0)for i in range(K)]
         ref={}
         def ev(L):
            v=0
            for e,w in L:
               if e not in ref:
                 z=1
                 for i,k in enumerate(e):
                    if k:z=z*pow(vals[i],k,pr)%pr
                 ref[e]=z
               v+=w*ref[e]
            return v%pr
         tmp=[(ev(a),ev(b))for a,b in raw]
         if any(not b for a,b in tmp):continue
         U=[a*pow(b,-1,pr)%pr for a,b in tmp]
         R=defaultdict(int);sp=lambda x:[(j,w)for j,w in enumerate(x)if w]
         for g,s in enumerate(map(mod,Sc)):
           X=sp(U[ig[g]*A:(ig[g]+1)*A]);Y=sp(U[size+g*off:size+g*off+B]);Z=sp(U[size+g*off+B:size+(g+1)*off])
           for (i,u),(j,v),(k,w)in product(X,Y,Z):R[(i*B+j)*C+k]+=s*u*v*w
         residues=[(i,(R[i]-int(i in want))%pr)for i in set(R)|want if (R[i]-int(i in want))%pr]
         tests.append(dict(S=[ids[j]for j in S],vals=vals,fail=len(residues),first=[(int(i),int(v))for i,v in residues[:2]]))
         if residues:bad.append(S);print(tests[-1],time.perf_counter()-tt,flush=True);break
   out=dict(ids=ids,edges=[sorted(s)for s,Z in edges],minimal_observed_residual_supports=[[ids[j]for j in S]for S in bad],tests=tests,scope='Nonzero exact mod-prime evaluation proves this specific chart splice fails, while all-zero evaluations do not certify its identity.')
   (p/'F259-FULL-GROUPED-CHART-SPLICE-SCOUT.json').write_text(json.dumps(out,indent=2)+'\n')
   print('scout complete',len(tests),out['minimal_observed_residual_supports'],time.perf_counter()-tt,flush=True)
   return
 C0=one
 for _,b in V0:C0*=b//C0.gcd(b)
 D0=[a*(C0//b)for a,b in V0]
 print('joined sparse',len(C0.to_dict()),sum(len(X.to_dict())for X in D0),time.perf_counter()-tt,flush=True)
 R=defaultdict(lambda:zero)
 def S0(X):return [(i,x)for i,x in enumerate(X)if x]
 for g in range(n):
    U=S0(D0[ig[g]*A:(ig[g]+1)*A]);V=S0(D0[size+g*off:size+g*off+B]);W=S0(D0[size+g*off+B:size+(g+1)*off])
    for (i,u),(j,v),(k,w) in product(U,V,W):R[(i*B+j)*C+k]+=Sc[g]*u*v*w
 rhs=C0*C0*C0
 for i,j,k in product(*map(range,q)):R[((i*q[1]+j)*B+j*q[2]+k)*C+k*q[0]+i]-=rhs
 hist=Counter(tuple(ids[i]for i in range(K)if e[i])for R0 in R.values()if R0 for e in R0.to_dict())
 # Inclusion-minimal sets of vars that need a mixed-chart correction.
 min_bad=[L for L in hist if not any(set(t)<set(L)for t in hist)]
 out=dict(ids=ids,edges=[sorted(s)for s,Z in edges],exact=not hist,checked=len(R),den_terms=len(C0.to_dict()),num_terms=sum(len(X.to_dict())for X in D0),minimal_obstruction_supports=[[X,hist[X]]for X in sorted(min_bad)],bad_rows=sum(bool(r)for r in R.values()),seconds=time.perf_counter()-tt)
 if not hist:
   sr=lambda Z:[[list(map(int,a)),str(w)]for a,w in Z.to_dict().items()]
   out.update(denominator=sr(C0),numerators=list(map(sr,D0)))
 (p/'F259-FULL-GROUPED-CHART-SPLICE.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
 print({a:b for a,b in out.items()if a not in ['denominator','numerators']},flush=True)
if __name__=='__main__':run(sys.argv[1])
