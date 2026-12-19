"""Exact rational C solver along a linear B direction with A frozen; certify every rational deletion parameter."""
from itertools import product,combinations
from collections import Counter
import json,time,sys
from pathlib import Path
from flint import fmpq_mat,fmpq_poly,fmpq
from F199_fixed_A_higher_order_lift import prepare
from F40_cross_group_rank_substitution import cols,rows,ys,sha,try_column
from F196_groupwise_row_column_exact_lines import sol
from F68_block_channel_transfer_scout import check_q
from F176_full_tensor_nine_columns_cross_group import unpack
from F04_materialize_grouped_outer import put
from compose_E20_exact_rectangular import pack
from fractions import Fraction
from F175_r45_independent_receiver_atlas import p

def interp(X,Y):
   f=fmpq_poly();G=fmpq_poly([1])
   for x,y in zip(X,Y,strict=True):
      f+=G*((y-f(x))/G(x));G*=fmpq_poly([-x,1])
   return f

def run(path,prime,menu):
    K,T,d,I,VV,S,gg=prepare(path,prime);q=tuple(K['shape']);A,B,C=d;n=len(T);off=B+C
    U0=fmpq_mat([[W[0].entries()[i]*W[1].entries()[j]for W in T]for i,j in product(range(A),range(B))])
    C0=fmpq_mat([W[2].entries()for W in T]);Q0=U0*C0;choose=ys(U0.transpose());assert len(choose)==n
    O=rows(U0,choose);Oi=O.inv();T0=rows(Q0,choose)
    direct=[]
    # Exact tangent-complement representatives, pair combinations, and
    # individual chart basis directions. Repeated projective B rays deduplicated.
    for a in S:direct.append((f'complement-{a}',cols(VV,[a])))
    for a,b in combinations(S,2):
       for e in (-1,1):direct.append((f'complement-{a}{e:+d}*{b}',cols(VV,[a])+e*cols(VV,[b])))
    if menu>=2:
       for a in range(VV.ncols()):direct.append((f'raw-{a}',cols(VV,[a])))
    out=[];ct=Counter();seen=set();start=time.perf_counter();best=n
    for name,X in direct:
       B1=[list(X[g*off:g*off+B,0].entries())for g in range(n)] if False else [[X[g*off+i,0]for i in range(B)]for g in range(n)]
       v=next((x for W in B1 for x in W if x),None)
       if v is None:continue
       sig=tuple(tuple(r/v for r in X)for X in B1)
       if sig in seen:continue
       seen.add(sig);ct['tried nonzero distinct directions']+=1
       U1=fmpq_mat([[T[g][0].entries()[i]*B1[g][j]for g in range(n)]for i,j in product(range(A),range(B))])
       M=Oi*rows(U1,choose);Cout={};Us={};selected={};cc=Counter()
       def at(t,roots=False):
          U=U0+t*U1;M0=O+t*rows(U1,choose)
          if M0.rank()==n:
             C1=M0.inv()*T0
             if U*C1==Q0:return C1,list(range(n))
             return None
          if not roots:return ()
          ix=ys(U);V=cols(U,ix);iy=ys(V.transpose());C1=rows(V,iy).inv()*rows(Q0,iy)
          return (C1,ix)if V*C1==Q0 else None
       bad=False;tj=1
       for t in (1,-1,2,-2):
          k=at(fmpq(t))
          if k is None:bad=True;break
          if k:Cout[fmpq(t)]=k[0]
       if bad:ct['fast inconsistency']+=1;continue
       Cout[fmpq(0)]=C0
       for t in range(3,2*n+6):
          dt=fmpq(t);k=at(dt)
          if k is None:bad=True;break
          if k:Cout[dt]=k[0]
          if len(Cout)>=n+1:break
       if bad or len(Cout)<n+1:ct['generic test failed']+=1;continue
       ct['certified rational families']+=1
       # A nonzero rational root of det(I+tM) occurs at t=-1/lambda
       # for a rational nonzero eigenvalue lambda of M.
       poly=M.charpoly();poles={-1/x for x,m in poly.roots()if x};den=fmpq_poly([1]);Den=poly.coeffs()
       P=fmpq_poly([(-1)**k*Den[n-k]for k in range(n+1)]);assert P(0)==1
       for t in list(Cout)[:4]:assert P(t)==(O+t*rows(U1,choose)).det()/O.det()
       ts=sorted(Cout);cnt=0;De=[P(t) for t in ts]
       for i in range(n):
          j=next(j for j,x in enumerate(C0.tolist()[i])if x)
          F=interp(ts,[v*Cout[t][i,j]for t,v in zip(ts,De,strict=True)])
          assert F.degree()<=n-1
          for z,k in F.roots():
             if z:poles.add(z)
          cnt+=1
       res=[]
       for t in sorted(poles):
          K0=at(t,True)
          if K0 is None:
             res.append(dict(param=str(t),source_solve=False));continue
          C1,ix=K0
          W=[]
          for j,g in enumerate(ix):
             Aa=T[g][0].entries();Bb=[x+t*y for x,y in zip(T[g][1].entries(),B1[g],strict=True)];Cc=C1.tolist()[j]
             if all(any(v)for v in [Aa,Bb,Cc]):
                W.append((Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(R)if w}for R in (Aa,Bb,Cc))))
          rank=len(W);Z=dict(param=str(t),source_solve=True,rank=rank)
          if rank<best:
             Q,V=pack(q,W);assert check_q(Q,unpack(Q,V))
             z=f'3x3x9_m{rank}_Q_F204-B-linear-C-rational.txt.gz';Z['archive']=z;Z['raw_sha']=put(p/z,Q,rank,iter(V));best=rank
             print('found exact physical',Z,flush=True)
          res.append(Z)
       a=dict(direction=name,proved_by_points=len(Cout),minor_det_degree=P.degree(),candidate_parameters=res)
       out.append(a);print(name,len(Cout),'specials',len(res),'max rank improvement',n-best,flush=True)
       (p/f'F204-EXACT-B-LINEAR-C-RATIONAL-{Path(path).stem}.json').write_text(json.dumps(dict(records=out,stats=ct,best=best,scope='Finite tangent direction menu. For each proven B-linear line exact generic identity follows from 64 distinct full-rank consistency witnesses, since all augmented 64-row minors have degree at most63 with the target column constant. All exceptional rational deletion parameters checked via a chosen maximal determinant and one C numerator per term.'),indent=2)+chr(10))
    print(ct,'families',len(out),'best',best,time.perf_counter()-start,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else 65521,int(sys.argv[3])if len(sys.argv)>3 else 1)
