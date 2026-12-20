"""Exact two-stage additive compiler from block factor factorizations, no matrix scheme provenance needed."""
from collections import defaultdict,Counter
from itertools import product,permutations
from fractions import Fraction
from random import Random
from flint import fmpq,fmpq_mat
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys
from F206_rational_pencil_arithmetic_optimizer import arith
from F272_weighted_stock_best_adjoint import compile_row,run_row
from F211_verify_stochastic_signed_cse import trans
from F176_full_tensor_nine_columns_cross_group import unpack
from compose_E20_exact_rectangular import pack,permute
from F04_materialize_grouped_outer import put
from F175_r45_independent_receiver_atlas import p
import json,time,sys,os

def build(U,shape,inn,style):
    # Sparse forms with flattening q = (outer_i,inner_i,outer_j,inner_j).
    dims=[(x+y-1)//y for x,y in zip(shape,inn,strict=True)];P,Q=dims;r,s=inn;a,b=shape
    skin=P*Q;sub=r*s
    E={}
    for i,j in product(range(a),range(b)):
       e=(i//r)*Q+(j//s);f=(i%r)*s+(j%s);E[e,f]=i*b+j
    D0={};V=[];cache={};out=[]
    for i,U0 in enumerate(U):
       S=fmpq_mat(skin,sub)
       for k,w in U0:
          i0,j0=divmod(k,b);e=(i0//r)*Q+j0//s;f=(i0%r)*s+j0%s
          S[e,f]=fmpq(str(w))
       if style: S=S.transpose()
       I=ys(S);M=cols(S,I);J=ys(M.transpose());D=rows(M,J).inv()*rows(S,J);assert M*D==S
       R0=defaultdict(fmpq)
       for k in range(len(I)):
          L=[(j,M[j,k])for j in range(M.nrows())if M[j,k]]
          # Second-stage coefficient carries first-stage content.
          t=next(w for j,w in L)
          L=tuple((j,w/t)for j,w in L)
          for h in range(D.ncols()):
             if not D[k,h]:continue
             K=[]
             for q0,w in L:
                key=(q0,h)if not style else(h,q0)
                if key in E:K.append((E[key],w))
             if not K:continue
             K=tuple(sorted(K))
             ak=next(w for j,w in K);K=tuple((j,w/ak)for j,w in K)
             key=K
             j=D0.get(key)
             if j is None:j=len(V);V.append(K);D0[key]=j
             R0[j]+=ak*t*D[k,h]
       # Replay each composed sparse linear form against original input coordinates.
       U1=defaultdict(fmpq)
       for j,w in R0.items():
          for a0,b0 in V[j]:U1[a0]+=w*b0
       assert {a0:w for a0,w in U1.items()if w}=={j:fmpq(str(w))for j,w in U0}
       out.append(tuple(sorted((j,w)for j,w in R0.items()if w)))
    ued=sorted({j for R in out for j,w in R});mp={j:i for i,j in enumerate(ued)}
    V=[V[j]for j in ued];out=[tuple((mp[j],w)for j,w in R)for R in out]
    assert len({i for R in V for i,w in R})==a*b
    return V,out
def simple_cost(W,n):
    # Fast admissibility screen using independent forms with scaled input cache.
    Z=set();A=sum(max(len(R)-1,0)for R in W)
    for R in W:
       for j,w in R:
          if abs(w)!=1:Z.add((j,abs(w)))
    dbl=sum(w==2 for j,w in Z)
    return A+dbl,len(Z)-dbl
def tape(U,n,cap,only_direct=False):
    R=compile_row(U,n,cap)
    # This map must execute forward, either via forward tape or adjoint of reverse tape.
    if only_direct:return R
    O=compile_row(trans(U,n),len(U),cap);O.update(input=n,outputs=len(U),transposed=True,adds=O['adds']+n-len(U))
    return min([R,O],key=lambda t:(t['adds']+t['scales'],t['scales'],t['adds']))

def run(fn,cap,Wcap):
 tt=time.perf_counter();q,T=get(fn)
 # Canonical effective leaf orientation used in F145.
 Q=(6,24,11);W=[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(V)if w}for V in U))for U in T];q,W=pack(q,W)
 q,W=permute((q,W),next(pi for pi in permutations(range(3))if tuple(q[i]for i in pi)==Q));assert q==Q
 T=[[M.entries()for M in U]for U in unpack(q,W)]
 A,B,C=zip(*T,strict=True);ad,s,O=arith(A,B,C)
 # Compile all three as physical-to-form maps and adjoint the last once.
 O[2]=trans(O[2],len(T))
 raw=q[0]*q[1],q[1]*q[2],q[2]*q[0]
 pe=([(2,3),(3,3),(3,4),(3,6),(3,8),(3,12),(2,6)],
     [(3,2),(3,3),(3,6),(3,4),(6,2),(6,3),(6,4),(6,6),(12,2),(12,3),(24,1),(24,2)],
     [(1,3),(2,3),(3,3),(6,3),(3,2),(3,6)])
 R=[]
 for j,U in enumerate(O):
    d0=q[j],q[(j+1)%3];n0=raw[j]
    opts=[]
    for e in pe[j]:
       if any(x>y for x,y in zip(e,d0,strict=True)):continue
       for t in (0,1):
          V,Z=build(U,d0,e,t)
          aa,sa=simple_cost(V,n0);ab,sb=simple_cost(Z,len(V))
          opts.append((aa+ab+sa+sb,e,t,V,Z))
    opts.sort(key=lambda t:(t[0],t[1],t[2]));print('leg',j,'best stem estimates',[(z,e,t,len(V),max(map(len,Z)))for z,e,t,V,Z in opts[:Wcap]],time.perf_counter()-tt,flush=True)
    # Direct baseline with exactly the same stochastic budget, no enormous inverse
    # pair tables for the raw 950-form transpose.
    H=tape(U,n0,cap,True);base=dict(adds=H['adds']+(len(T)-n0 if j==2 else 0),scales=H['scales'],tapes=[H])
    S=[]
    for z,e,t,V,Z in opts[:Wcap]:
       A=tape(V,n0,cap,True);B=tape(Z,len(V),cap,True)
       # The composition of both coefficient-exact tapes was checked against
       # the source by build(). For C the transpose adds outputs minus inputs.
       d=A['adds']+B['adds']+(len(T)-n0 if j==2 else 0);s0=A['scales']+B['scales']
       S.append(dict(inn=e,side=t,adds=d,scales=s0,tapes=[A,B],virtual=len(V)))
       print('leg',j,e,t,'counts',d,s0,'baseline',base['adds'],base['scales'],time.perf_counter()-tt,flush=True)
    C=min(S+[base],key=lambda r:(r['adds']+r['scales'],r['scales'],r['adds']))
    R.append(dict(leg=j,chosen=C,baseline=base,other_layouts=[{a:b for a,b in u.items()if a!='tapes'}for u in S]))
    P0=dict(archive=fn,shape=q,products=len(T),directions=R,adds=sum(r['chosen']['adds']for r in R),scales=sum(r['chosen']['scales']for r in R),
       baseline_adds=sum(r['baseline']['adds']for r in R),baseline_scales=sum(r['baseline']['scales']for r in R),seconds=time.perf_counter()-tt,
       scope='Every rational composite linear row replayed against the oriented exact source, then matched signed weighted CSE budget on each linear stage. C uses exact stagewise adjoint adds accounting. The physical decomposition is unchanged.')
    (p/f'F309-R950-BLOCK-FACTOR-TWO-STAGE-CSE-cap{cap}-layouts{Wcap}.json').write_text(json.dumps(P0,separators=(',',':'))+'\n')
 print({a:b for a,b in P0.items()if a!='directions'},flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
