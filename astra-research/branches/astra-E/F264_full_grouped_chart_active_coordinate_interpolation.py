"""Reconstruct a joint 10-direction chart via per-coordinate homogeneous sparse slots."""
from F261_grouped_chart_sparse_homogeneous_interpolation import series,recover_line
from F228_full_seven_box_chart import enum
from F193_nine_column_exact_tangent_lift import rr
from F207_reconstruct_exact_nonlinear_rank63_curves import pv,cols0,rows0
from flint import nmod_mat,fmpq_mpoly_ctx,fmpq
from itertools import product
from collections import defaultdict,Counter
from random import Random
import json,time,sys,os
from F175_r45_independent_receiver_atlas import p

def run(lift,inds,deg,n):
 t0=time.perf_counter();pr=int(os.environ.get('F264_PRIME',65521));K=len(inds);rng=Random(264);dest=p/(os.environ.get('F264_TAG','F264-C411-GROUPED-EXACT-CHART-')+''.join(map(str,inds))+'.json')
 def tor(v):return [v[inds.index(j)]if j in inds else 0 for j in range(10)]
 def recover(L):
   meta=None;O=[]
   for a,S,bad,meta in series(lift,n,map(tor,L)):
      v=tuple(a[j]for j in inds)
      if bad:print('formal failure',v,bad,flush=True);continue
      W=recover_line(S,pr,deg,deg)
      if W is None:print('line degree insufficient',v,flush=True);continue
      O.append((v,W))
      if len(O)%10==0:print('usable',len(O),len(L),time.perf_counter()-t0,flush=True)
   return O,meta
 base0=tuple(rng.randrange(1,pr)for _ in range(K));runs=[base0];grid=[]
 for j in range(K):
    L=[base0[:j]+(rng.randrange(1,pr),)+base0[j+1:]for _ in range(deg+2)];grid.append([base0,*L]);runs.extend(L)
 cache=dest.with_name(dest.stem+'-axis-sweep.json')
 if cache.exists():A0=json.loads(cache.read_text())
 else:
    O,meta=recover(runs)
    A0=[[list(x),y]for x,y in O];cache.write_text(json.dumps(A0,separators=(',',':'))+'\n')
 D0={tuple(a):R for a,R in A0}
 NN=len(next(iter(D0.values())))
 Modes=[Counter((len(R[j][0])-1,len(R[j][1])-1)for R in D0.values()).most_common(1)[0][0]for j in range(NN)]
 caps=defaultdict(lambda:[0]*K)
 for j,L in enumerate(grid):
    Y=defaultdict(list)
    for i,(pd,qd) in enumerate(Modes):
       if max(pd,qd)<0:continue
       ix=tuple(a for a in L if a in D0 and (len(D0[a][i][0])-1,len(D0[a][i][1])-1)==(pd,qd))
       for mode,d in enumerate((pd,qd)):
          for k in range(d+1):Y[(k,ix)].append((i,mode))
    for (k,ix),g in Y.items():
       if len(ix)<k+1:raise RuntimeError(('insufficient degree probe',j,k,len(ix),g))
       V=nmod_mat([[pow(x[j],e,pr)for e in range(k+1)]for x in ix],pr)
       W=nmod_mat([[D0[a][i][mode][k]for i,mode in g]for a in ix],pr)
       U=rows0(V,range(k+1),pr).inv()*rows0(W,range(k+1),pr)
       assert V*U==W
       for h,(i,mode) in enumerate(g):
          caps[(i,mode,k)][j]=max((e for e in range(k+1)if U[e,h]),default=0)
 plist=list(map(lambda l:list(enum(K,l)),range(deg+1)));menu=defaultdict(list);mx=0
 for (i,mode,k),b in caps.items():
    c=tuple(e for e in plist[k] if all(B>=E for B,E in zip(b,e,strict=True)))
    if not c:continue
    menu[c].append((i,mode,k));mx=max(mx,len(c))
 print('sparse menu max',mx,'menu size',len(menu),'modes',Counter(Modes),'seconds',time.perf_counter()-t0,flush=True)
 O,meta=recover([tuple(rng.randrange(1,pr)for _ in range(K))for _ in range(mx+28)])
 assert len(O)>=mx
 X0=[{}for _ in range(NN)];Y0=[{}for _ in range(NN)]
 for mon,S in menu.items():
    buckets=defaultdict(list)
    for i,mode,k in S:
       ix=tuple(h for h,(_,R)in enumerate(O)if (len(R[i][0])-1,len(R[i][1])-1)==Modes[i]);buckets[ix].append((i,mode,k))
    for ix,test in buckets.items():
       P0=[O[h][0]for h in ix];nx=len(mon)
       assert len(ix)>=nx,(nx,len(ix))
       def f(a,e):
          t=1
          for i,k in enumerate(e):
             if k:t=t*pow(a[i],k,pr)%pr
          return t
       M=nmod_mat([[f(a,e)for e in mon]for a in P0],pr);R0=pv(M.transpose());assert len(R0)==nx
       B0=nmod_mat([[O[h][1][i][mode][k]for i,mode,k in test]for h in ix],pr)
       Z=rows0(M,R0,pr).inv()*rows0(B0,R0,pr)
       assert M*Z==B0
       for l,(i,mode,k) in enumerate(test):
          U=X0 if not mode else Y0
          for t,e in enumerate(mon):
             v=int(Z[t,l])
             if v:U[i][e]=fmpq(str(rr(v,pr)))
 J,q,T,d,G,ig,Sc,base,H,V,JC,size=meta;A,B,C=d;n0=len(T);off=B+C
 ctx=fmpq_mpoly_ctx.get(tuple('x'+str(i+1)for i in range(K)));O0=(0,)*K;zero=ctx.constant(0);one=ctx.constant(1)
 U=[(ctx.from_dict(a),ctx.from_dict(b)if b else one)for a,b in zip(X0,Y0,strict=True)]
 assert all(b.to_dict().get(O0,0)==1 for a,b in U)
 assert [a.to_dict().get(O0,0)for a,b in U]==base
 print('interpolation complete',time.perf_counter()-t0,flush=True)
 rhs={((i*q[1]+j)*B+j*q[2]+k)*C+k*q[0]+i for i,j,k in product(*map(range,q))}
 positions=defaultdict(list);S0=lambda U:[(i,x)for i,x in enumerate(U)if x[0]]
 for g in range(n0):
    a=S0(U[ig[g]*A:(ig[g]+1)*A]);b=S0(U[size+g*off:size+g*off+B]);c=S0(U[size+g*off+B:size+(g+1)*off])
    for (i,u),(j,v),(k,w)in product(a,b,c):
       positions[(i*B+j)*C+k].append((Sc[g]*u[0]*v[0]*w[0],u[1]*v[1]*w[1]))
 fail=[];checked=0
 for i in set(positions)|rhs:
    X=positions[i]+([(-one,one)] if i in rhs else []);D=one
    for a,b in X:D*=b//D.gcd(b)
    Z=sum((a*(D//b)for a,b in X),zero);checked+=1
    if Z:fail.append([i,[[list(map(int,e)),str(w)]for e,w in Z.to_dict().items()]])
 D0=[a.to_dict()for a,b in U];D1=[b.to_dict()for a,b in U];deriv=[]
 for j in range(K):
    e=tuple(int(i==j)for i in range(K));deriv.append([[i,str(z)]for i,(a,b)in enumerate(zip(D0,D1,strict=True))if (z:=a.get(e,0)-a.get(O0,0)*b.get(e,0))])
 ser=lambda a:[[list(map(int,e)),str(w)]for e,w in a.to_dict().items()]
 out=dict(axes=inds,interpolated_lines=len(O),sampled_axis_lines=len(A0),max_monomial_menu=mx,exact=not fail,checked=checked,residuals=fail,derivatives=deriv,numerators=[ser(a)for a,b in U],denominators=[ser(b)for a,b in U],source=J['source'],seconds=time.perf_counter()-t0,scope='Symbolic rational chart proof via independent cleared tensor identities. Finite field Q and P degrees/support are only reconstruction guesses; exact replay settles soundness.')
 dest.write_text(json.dumps(out,separators=(',',':'))+'\n')
 print('exact',not fail,'checked',checked,'bad',len(fail),time.perf_counter()-t0,flush=True)
if __name__=='__main__':run(sys.argv[1],list(map(int,sys.argv[2].split(','))),int(sys.argv[3]),int(sys.argv[4]))
