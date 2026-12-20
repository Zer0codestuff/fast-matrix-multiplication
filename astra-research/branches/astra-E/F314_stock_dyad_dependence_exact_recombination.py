"""Look for all-mode dyad dependence in two repeated Orly rank stocks."""
from collections import defaultdict,Counter
from itertools import product
from fractions import Fraction
from random import Random
from flint import fmpq,nmod_mat
from F258_stock_arithmetic_exact_beam import get
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod,pv
from F193_nine_column_exact_tangent_lift import rr
from F176_full_tensor_nine_columns_cross_group import unpack
from compose_E20_exact_rectangular import pack
from F68_block_channel_transfer_scout import check_q
from F04_materialize_grouped_outer import put
from F175_r45_independent_receiver_atlas import p
import json,time,sys

def run(files):
 tt=time.perf_counter();O=[];prime=65521;rng=Random(314)
 for fn in files:
    q,T=get(fn);d=[q[j]*q[(j+1)%3]for j in range(3)];n=len(T);L=[[[(i,Fraction(str(w)))for i,w in enumerate(V)if w]for V in U]for U in T]
    Modes=[]
    for ax in range(3):
       a,b=[j for j in range(3)if j!=ax];V=defaultdict(list)
       for i,U in enumerate(L):
          for (j,u),(k,v) in product(U[a],U[b]):V[j*d[b]+k].append((i,u*v))
       r0=list(V);s0=sorted(r0,key=lambda i:(len(V[i]),i));N0=range(n);mod=lambda w:rational_mod(w,prime)
       bas={};r=[]
       for k in s0:
          z={i:mod(w)for i,w in V[k]if mod(w)}
          while z:
             i=min(z);w=z[i]
             if i not in bas:
                v=pow(w,-1,prime);bas[i]={a:w*v%prime for a,w in z.items()};r.append(k);break
             for a,v in bas[i].items():
                s=(z.get(a,0)-v*w)%prime
                if s:z[a]=s
                elif a in z:del z[a]
          if len(r)==n:break
       rec=dict(axis=ax,rows_touched=len(r0),mod_rank_lower=len(r),prime=prime,nonzero_minor_rows=r)
       if len(r)<n:
          X=nmod_mat(len(r),n,prime)
          for i,k in enumerate(r):
             for j,w in V[k]:X[i,j]=mod(w)
          K,s=X.nullspace();assert n-s==len(r)
          try:
            E=[{i:rr(int(K[i,j]),prime)for i in range(n)if K[i,j]}for j in range(s)]
            assert all(all(not sum(w*U.get(i,0)for i,w in R)for R in V.values())for U in E)
          except (AssertionError, ValueError)as e:rec['lifting_failure']=type(e).__name__
          else:
            rec['exact_nullity']=s
            for index,U in enumerate(E):
                k=next(iter(U));w=U[k];out=[]
                for i,R in enumerate(T):
                   if i==k:continue
                   X0=[tuple(V)for V in R];S=U.get(i,0)
                   if S:
                      X0[ax]=tuple(a0-fmpq(str(S/w))*b0 for a0,b0 in zip(X0[ax],T[k][ax],strict=True))
                   if all(any(V)for V in X0):out.append((Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(V)if w}for V in X0)))
                Q,Z=pack(q,out);assert len(Z)<n and check_q(Q,unpack(Q,Z))
                f=p/('x'.join(map(str,Q))+f'_m{len(Z)}_Q_F314-dyad-recombination-{ax}-{index}.txt.gz');h0=put(f,Q,len(Z),iter(Z));rec['archive']=f.name;rec['raw_sha']=h0
                print('FOUND',f.name,h0,flush=True);break
       Modes.append(rec);print(fn,ax,len(r),len(r0),rec.get('archive'),time.perf_counter()-tt,flush=True)
    O.append(dict(source=fn,shape=q,rank=n,legs=Modes));(p/'F314-STOCK-DYAD-RECOMBINATION-EXACT.json').write_text(json.dumps(dict(records=O,scope='Dyad-map modular row lower witnesses, exact kernel lifts and physical replays if any. Limited to direct single-leg recombination of these explicit schemes, no global rank result.'),indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1:])
