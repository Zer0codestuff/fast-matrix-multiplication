"""Finite exact arithmetic search in reconstructed c411 rational surfaces."""
from itertools import product,combinations
from collections import Counter
import json,time,sys,random
from pathlib import Path
from fractions import Fraction
from flint import fmpq,fmpq_poly,fmpq_mpoly_ctx
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack
from F68_block_channel_transfer_scout import check_q
from F206_rational_pencil_arithmetic_optimizer import compute
from F217_global_isotropy_arithmetic_descent import shear
from F04_materialize_grouped_outer import put
from F175_r45_independent_receiver_atlas import p
from compose_E20_exact_rectangular import pack
from five_cut_transport import ROOT

def run(bundle,dim,mode,cap):
  t0=time.perf_counter();J=json.loads(Path(bundle).read_text());q=(3,3,9)
  rec=next(r for r in reversed(J['records'])if len(r['ids'])==dim and r['surfaces']);F=rec['surfaces'][0]
  ctx=fmpq_mpoly_ctx.get(tuple(f'x{i+1}'for i in range(dim)));X=ctx.gens()
  Z0=ctx.from_dict({tuple(k):fmpq(w)for k,w in F['denominator']})
  polys=[ctx.from_dict({tuple(k):fmpq(w)for k,w in V})for V in F['numerators']]
  # Reduce each coefficient against each input-factor of the known denominator.
  factors=Z0.factor()[1];assert all(k==1 for U,k in factors)
  E=[]
  for f in polys:
     if not f:E.append(((),()));continue
     D=ctx.constant(1)
     for U,k in factors:
        Q,R=divmod(f,U)
        if not R:f=Q
        else:D*=U
     E.append((tuple((tuple(map(int,e)),w)for e,w in f.to_dict().items()),tuple((tuple(map(int,e)),w)for e,w in D.to_dict().items())))
  U=list(dict.fromkeys(E));index={a:i for i,a in enumerate(U)};E=[index[z]for z in E]
  f=ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'/J['source'];_,V=exported(f);T=unpack(q,V)
  n=len(T);A0=[P[0].entries()for P in T];B=C=27;off=B+C
  old=[[P[0].entries(),P[1].entries(),P[2].entries()]for P in T]
  pos=(0,)*dim;Fprev={}
  def forms(z,gauge=True):
     S={}
     def poly(L):
        if L not in S:
           out=0
           for e,w in L:
             total=w
             for a,b in zip(z,e,strict=True):
                if b:total*=a**b
                if not total:break
             out+=total
           S[L]=out
        return S[L]
     S0=[]
     for x,y in U:
        if not x:S0.append(fmpq(0));continue
        d=poly(y)
        if not d:return None
        S0.append(poly(x)/d)
     W=[S0[i]for i in E];T0=[[A0[g],W[g*off:g*off+B],W[g*off+B:(g+1)*off]]for g in range(n)]
     if gauge:
        T0=shear(T0,q,2,0,6,-1);T0=shear(T0,q,2,1,4,-1)
     return T0
  assert forms(pos,False)==old
  gauged=forms(pos);v0,sa,sb=compute(*zip(*gauged,strict=True));print('dim',dim,'reduced polys',len(U),'baseline',v0,sa,sb,flush=True)
  aliases={}
  def param(z):
     if z not in aliases:aliases[z]=forms(z)
     return aliases[z]
  R=[];best=(sum(v0),v0);ct=Counter()
  options=[tuple(fmpq(x)for x in ('-2','-3/2','-1','-1/2','0','1/2','1','3/2','2'))for j in range(dim)]
  small=tuple(fmpq(x)for x in (-1,0,1))
  Q0=list(product(*[small for i in range(dim)]))
  Q0.sort(key=lambda t:(sum(bool(x)for x in t),t));visited=set()
  def branch(z):
     nonlocal best
     if z in visited:return None
     visited.add(z)
     f=param(z)
     if f is None:ct['pole']+=1;return None
     ct['regular']+=1
     keep=[w for w in f if all(any(v)for v in w)]
     if len(keep)<n:
        X=[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(V)if w}for V in S)) for S in keep]
        Q,Z=pack(q,X);assert check_q(Q,unpack(Q,Z));n0=len(Z)
        dest=f'3x3x9_m{n0}_Q_F226-exact-surface-degenerate.txt.gz';h=put(p/dest,Q,n0,iter(Z));a=dict(param=list(map(str,z)),rank=n0,archive=dest,raw_sha=h)
        R.append(a);print('product drop',a,flush=True)
     s,a,b=compute(*zip(*f,strict=True));key=(sum(s),s)
     if key<best:
        best=key
        X=[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(V)if w}for V in S))for S in keep]
        Q,Z=pack(q,X);assert check_q(Q,unpack(Q,Z))
        dest=f'3x3x9_m{len(Z)}_Q_F226-surface-d{dim}-arith-{s[0]}-{s[1]}.txt.gz';h=put(p/dest,Q,len(Z),iter(Z))
        a0=dict(param=list(map(str,z)),rank=len(Z),ledger=s,naive=a,naive_nonunit=b,archive=dest,raw_sha=h);R.append(a0);print('better',a0,flush=True)
     return key
  def single_roots(z,i):
     vals=set(options[i])
     def f(L):
        v=[fmpq(0)]*(max([e[i]for e,w in L]+[0])+1)
        for e,w in L:
           for j,b in enumerate(e):
              if j!=i and b:w*=fmpq(z[j])**b
           v[e[i]]+=w
        return fmpq_poly(v)
     for x,y in U:
        if not x:continue
        L,R=f(x),f(y)
        if not R:continue
        for a in (-1,0,1):
           F=L-a*R
           if F.degree()>0:vals.update(v for v,k in F.roots() if R(v))
     return sorted(vals)
  acc=[]
  for z in Q0:
     key=branch(z)
     if key is not None:acc.append((key,z))
     if len(visited)>=cap:break
  rng=random.Random(632219)
  for m in range(8):
     if len(visited)>=cap:break
     rng.shuffle(acc);use=sorted(acc,key=lambda v:v[0])[:(12 if mode else 3)];new=[]
     for k,z in use:
        for i in range(dim):
           for u in single_roots(z,i):
              w=z[:i]+(u,)+z[i+1:];v=branch(w)
              if v is not None:new.append((v,w))
              if len(visited)>=cap:break
           if len(visited)>=cap:break
        if len(visited)>=cap:break
     if not new:break
     acc.extend(new)
  while len(visited)<cap and mode:
     w=tuple(rng.choice(S)for S in options)
     if w in visited:continue
     branch(w)
  S=dict(source=J['source'],direction_ids=rec['ids'],internal_dim=dim,baseline=v0,best=best,points=len(visited),stats=ct,records=R,seconds=time.perf_counter()-t0,scope='Finite exact rational surface grid. Reduced coefficient denominators. Same two global shears and measured shared signed CSE budget on untouched source. Does not enumerate all rational parameters or assess global rank.')
  (p/f'F226-EXACT-SURFACE-d{dim}-COEFFICIENT-ROOT-ARITHMETIC.json').write_text(json.dumps(S,indent=2)+chr(10));print({k:v if k!='records'else len(v)for k,v in S.items()},flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
