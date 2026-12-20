"""Reparse the source and verify the rational decomposition by tagwise denominator divisors."""
from itertools import product
from collections import defaultdict, Counter
from pathlib import Path
import json,time,sys,hashlib
from flint import fmpq,fmpq_mpoly_ctx
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack
from five_cut_transport import ROOT
from F175_r45_independent_receiver_atlas import p

def run(cert):
  tt=time.perf_counter();f=Path(cert);raw=f.read_bytes();E=json.loads(raw)
  if E['source'].endswith('.txt.gz'):
     from F258_stock_arithmetic_exact_beam import get
     from compose_E20_exact_rectangular import pack
     from fractions import Fraction
     q,T=get(E['source'])
     Q,Z=pack(q,[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(a)if w}for a in U))for U in T]);T=unpack(Q,Z)
  else:q,T=exported(ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'/E['source']);T=unpack(q,T)
  a,b,c=q;A,B,C=a*b,b*c,c*a
  k=len(E['axes']);z=(0,)*k
  ctx=fmpq_mpoly_ctx.get(tuple('u'+str(i)for i in range(k)));one=ctx.constant(1);zero=ctx.constant(0)
  cv=lambda K:ctx.from_dict({tuple(e):fmpq(w)for e,w in K})
  N=[cv(K)for K in E['numerators']];D=[cv(K)for K in E['denominators']];assert len(N)==len(D)
  G={};P=[];W=[]
  for U in T:
     X=U[0].entries();s=next(w for w in X if w);Y=tuple(w/s for w in X)
     if Y not in G:G[Y]=len(G)
     P.append(G[Y]);W.append(s)
  NN=len(G)*A;assert len(N)==NN+len(T)*(B+C)
  for g,R in enumerate(T):
     j=P[g]
     for u,Q in enumerate(R):
        L=[j*A,NN+g*(B+C),NN+g*(B+C)+B][u]
        for x,t in enumerate(Q.entries()):
           i=L+x;assert D[i].to_dict().get(z,0)==1
           assert N[i].to_dict().get(z,0)*(W[g]if u==0 else 1)==t
  F=[];Pd=[];idx={}
  for k0,D0 in enumerate(D):
     d0=tuple(D0.to_dict().items())
     if d0 not in idx:
        s,C0=D0.factor()
        M=Counter()
        for v,r in C0:
           u=v.to_dict().get(z,0);assert u
           H=v/u;s*=u**r;f0=tuple(sorted(H.to_dict().items()))
           if f0 not in Pd:Pd.append(f0)
           M[Pd.index(f0)]+=int(r)
        assert s==1
        idx[d0]=M
     F.append(idx[d0])
  Den=[ctx.from_dict(dict(X))for X in Pd]
  O=defaultdict(list)
  mul=0
  for g in range(len(T)):
     beg=(P[g]*A,NN+g*(B+C),NN+g*(B+C)+B)
     Z=[[(i,r)for i,r in enumerate(range(h,h+m))if N[r]]for h,m in zip(beg,(A,B,C),strict=True)]
     for (i,u),(j,v),(k,w)in product(*Z):
        O[(i,j,k)].append((W[g]*N[u]*N[v]*N[w],F[u]+F[v]+F[w]));mul+=2
  want={(i*b+j,j*c+k,k*a+i)for i,j,k in product(range(a),range(b),range(c))}
  terms=0;maxdeg=0;fail=[]
  for k in set(O)|want:
     L=O[k]+([(-one,Counter())]if k in want else [])
     R=Counter()
     for w,S in L:R|=S
     Z=zero
     for w,S in L:
        for i,k0 in (R-S).items():w*=Den[i]**k0;mul+=1
        Z+=w
     if Z:fail.append([list(k),len(Z.to_dict())])
     terms+=sum(len(w.to_dict())for w,S in L);maxdeg=max(maxdeg,sum(v*Den[i].total_degree()for i,v in R.items()))
  out=dict(source=E['source'],artifact=f.name,artifact_sha=hashlib.sha256(raw).hexdigest(),parameters=len(E['axes']),exact=not fail,failed=fail,
      checked_rows=len(set(O)|want),cleared_tensor_contributions=terms,polynomial_multiplications=mul,denominator_atoms=len(Den),
      degree_max_per_tensor_row=int(maxdeg),numerator_coords=sum(bool(x)for x in N),numerator_monomials=sum(len(x.to_dict())for x in N),seconds=time.perf_counter()-tt,
      scope='Independent source/group parser, factorwise denominator LCM recomputation, exact rationals in each tensor row. Not finite evaluation.')
  (p/f'F275-{f.stem}-REPLAY.json').write_text(json.dumps(out,indent=2)+'\n');print(out,flush=True)
if __name__=='__main__':run(sys.argv[1])
