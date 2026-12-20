"""Finite projective boundary receiver solves for all three contractions of the fixed-A chart."""
from itertools import product,combinations
from collections import defaultdict,Counter
from pathlib import Path
import json,time,sys,random
from flint import fmpq,fmpq_mpoly_ctx,fmpq_mat,nmod_mat
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack
from F68_block_channel_transfer_scout import check_q
from F40_cross_group_rank_substitution import cols,rows,ys
from F04_materialize_grouped_outer import put
from F175_r45_independent_receiver_atlas import p
from compose_E20_exact_rectangular import pack
from fractions import Fraction
from five_cut_transport import ROOT

def run(path,cap):
  t0=time.perf_counter();J=json.loads(Path(path).read_text());R=J['records'][-1];F=R['surfaces'][0];dim=len(R['ids']);assert dim==7
  q,V=exported(ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'/J['source']);T=unpack(q,V)
  xnames=tuple(f'x{i+1}'for i in range(dim));ctx=fmpq_mpoly_ctx.get(xnames)
  D=ctx.from_dict({tuple(k):fmpq(w)for k,w in F['denominator']})
  factors=[f/f.to_dict()[(0,)*7]for f,k in D.factor()[1]]
  P=[ctx.from_dict({tuple(k):fmpq(w)for k,w in V})for V in F['numerators']]
  B=q[1]*q[2];C=q[2]*q[0];A=q[0]*q[1];off=B+C;dd=(A,B,C);n=len(T)
  def norm(L):
     for f in factors:
        while True:
           Q=[divmod(g,f) for g in L]
           if any(r for q,r in Q):break
           L=[q for q,r in Q]
     g=None
     for a in L:
        if a:g=a if g is None else g.gcd(a)
        if g is not None and g.is_constant():break
     return [a//g for a in L]if g is not None and not g.is_constant() else L
  C0=[[norm(P[i*off:i*off+B])for i in range(n)], [norm(P[i*off+B:(i+1)*off])for i in range(n)]]
  U=[tuple(tuple((tuple(map(int,e)),w)for e,w in f.to_dict().items())for f in L)for A0 in C0 for L in A0]
  P0=list(dict.fromkeys([a for V in U for a in V]));index={a:i for i,a in enumerate(P0)};Ps=[[index[a]for a in V]for V in U]
  def poly(t,a):
     w0=0
     for e,w in a:
        x=w
        for u,v in zip(t,e,strict=True):
           if v:x*=u**v
           if not x:break
        w0+=x
     return w0
  regular=((0,)*7)
  a0=[O[0].entries()for O in T]
  def eval(t):
     F0=[poly(t,Q)for Q in P0];B0=[[F0[i]for i in V]for V in Ps]
     return [a0,B0[:n],B0[n:]]
  assert all(check_q(q,T) for _ in range(1))
  Q0=[]
  for j in range(3):
     a,b=[i for i in range(3)if i!=j]
     Goal=fmpq_mat(dd[a]*dd[b],dd[j])
     for i,k,l in product(*map(range,q)):
        s=(i*q[1]+k,k*q[2]+l,l*q[0]+i);Goal[s[a]*dd[b]+s[b],s[j]]=1
     Q0.append(Goal)
  # One random grid over each pole, including shared intersections on purpose.
  rng=random.Random(741231);pool=tuple(map(fmpq,('-2','-1','-1/2','0','1/2','1','2')))
  tags=[('base',i)for i in (0,1,3,4,5,6)]+[('E0',6),('E1',3)]
  pol=[{tuple(map(int,e)):w for e,w in g.to_dict().items()}for g in factors]
  M=[];seen=set()
  for name,j in tags:
     attempt=0;added=0
     while added<cap and attempt<4*cap+8:
        attempt+=1;t=[fmpq(0)]*7 if attempt==1 else [rng.choice(pool)for _ in range(7)]
        if name=='base':t[j]=fmpq(-1 if j in (0,1,3,6)else 1)
        elif name=='E0':
           if t[0]==-1:continue
           t[6]=-1/(1+t[0])
        else:t[3]=-1-t[6]-t[0]*t[6]
        s=tuple(t)
        if s in seen:continue
        seen.add(s);M.append((name,j,s));added+=1
  def mod(w,p):return int(w.numerator)*pow(int(w.denominator),-1,p)%p
  prime=65521;out=[];stats=Counter();best=n
  for tag,k,t in M:
     L=eval(t)
     for j in range(3):
        a,b=[i for i in range(3)if i!=j]
        Y=[[L[a][u][x]*L[b][u][y]for u in range(n)]for x,y in product(range(dd[a]),range(dd[b]))]
        try:A0=nmod_mat(len(Y),n,[mod(x,prime)for W in Y for x in W],prime)
        except ValueError:continue
        r=A0.rank();stats[(j,r)]+=1
        if r>=best:continue
        Z=Q0[j].tolist()
        M0=nmod_mat(len(Y),n+dd[j],[mod(x,prime)for Y0,Z0 in zip(Y,Z,strict=True)for x in Y0+Z0],prime)
        r0=M0.rank()
        if r0>r:continue # fixed sample screen; rank can drop modulo p, not an impossibility over Q.
        H=fmpq_mat(Y);ix=ys(H);V0=cols(H,ix);iy=ys(V0.transpose());S=rows(V0,iy).inv()*rows(Q0[j],iy)
        if V0*S!=Q0[j]:continue
        K=[]
        for i,k in enumerate(ix):
            Q0s=[list(L[m][k])for m in range(3)];Q0s[j]=S.tolist()[i]
            if not all(any(u)for u in Q0s):continue
            K.append((Fraction(1),tuple({u:Fraction(str(w))for u,w in enumerate(W)if w}for W in Q0s)))
        D0,V1=pack(q,K);assert check_q(D0,unpack(D0,V1))
        z=dict(tag=tag,k=k,param=list(map(str,t)),receiver_leg=j,n=len(V1),projective_dyad_rank=len(ix))
        if len(V1)<best:
           best=len(V1);fn=f'3x3x9_m{best}_Q_F247-primitive-boundary.txt.gz';z['archive']=fn;z['raw_sha']=put(p/fn,D0,best,iter(V1));print('physical',z,flush=True)
        out.append(z)
  O=dict(source=J['source'],poses=len(M),best_exact_rank=best,results=out,scans=[(j,r,n)for (j,r),n in stats.items()],seconds=time.perf_counter()-t0,
         scope='Finite boundary points, after full polynomial vector-content cancellation. Any exact consistent receiver solve yields a verified physical scheme. Modulo moment screens for each point are triage only, not a global impossibility argument.')
  (p/'F247-SEVEN-CHART-PRIMITIVE-BOUNDARY-RECEIVER-SOLVE.json').write_text(json.dumps(O,indent=2)+chr(10));print({k:v if k not in ('scans','results')else len(v)for k,v in O.items()},flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else 32)
