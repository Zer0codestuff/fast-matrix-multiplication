"""Reprice equal-rank completions from an independent stock source in the native outer leaf."""
from collections import Counter,defaultdict
from itertools import combinations
from fractions import Fraction
from random import Random
from flint import fmpq,fmpq_mat
from F299_stock_268_oblique_crop_completion import pull,boards,canonical,merge,apply
from F304_stock_cropped_grouped_channels_before_fill import grouped
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys
from F176_full_tensor_nine_columns_cross_group import unpack
from compose_E20_exact_rectangular import pack,permute
from F298_stock_orly74_matched_weighted_adjoint_beam import score
from F206_rational_pencil_arithmetic_optimizer import arith
from F309_factor_map_kronecker_channels_cse import simple_cost
from F318_double_axis_crop_full_B_border_completion import put_exact
from F175_r45_independent_receiver_atlas import p
import json,time,sys,hashlib
def run(name,limit):
   tt=time.perf_counter();q,T=get(name);q,U=pack(q,[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(V)if w}for V in W))for W in T]);X=unpack(q,U)
   b=next(R for R in boards(X,q,1,1)if R[1][0][0] and not any(R[1][0][1:]));Q,W,H,A=pull(X,q,1,1,b[1],b[2]);L,R=grouped(W,H[1],1,0);H0=fmpq_mat(R);I=ys(H0);assert len(I)==2
   RankH=cols(H0,I).tolist();V=[W0[1]for W0 in L];G=defaultdict(list);N=len(V[0])
   pool={}
   for t,(r,v) in enumerate(zip(RankH,V,strict=True)):
      if any(r):
         u,w=canonical(r);key=(u,tuple(x/w for x in v));pool.setdefault(key,t)
   search=[];hh=Counter();seen=set()
   for S in combinations(pool.values(),2):
      M=rows(cols(H0,I),list(S))
      if not M.det():continue
      F=-M.inv()*fmpq_mat([V[i]for i in S]);tag=tuple(F.entries())
      if tag in seen:continue
      seen.add(tag);W=apply(L,R,1,((list(S),I),F));T0,m=merge(W);rank=len(T0)
      hh[rank]+=1
      if rank>74:continue
      q,T=pack(Q,[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(U)if w}for U in W))for W in T0]);q,T=permute((q,T),(0,2,1))
      Y=[[V.entries()for V in W]for W in unpack(q,T)];A0,B0,C0=zip(*Y,strict=True)
      old,sc,Q0=arith(A0,B0,C0);z=sum(sum(simple_cost(X,1))for X in Q0)
      search.append((z,S,rank,Y,F))
   search.sort(key=lambda t:(t[0],t[1]));print('exact fills',hh,'best simple',[(z,S,rank)for z,S,rank,Y,F in search[:15]],time.perf_counter()-tt,flush=True)
   C=[]
   for z,S,rank,Y,F in search[:limit]:
      c=score(Y)[0];C.append((sum(c),c,z,S,rank,Y,F))
   C.sort(key=lambda u:(u[0],u[1],u[2],u[3]));O=[]
   for j,(W,c,z,S,r,Y,F0)in enumerate(C[:5]):
      name=f'2x8x6_m{r}_Q_F335-cropped-arithmetic-{j}.txt.gz';h0=put_exact((2,8,6),Y,name)
      D=dict(cost=c,raw_scalar_cost=z,pivots=list(S),completion=[[str(w)for w in V]for V in F0.tolist()],archive=name,sha=h0,products=r);O.append(D);print('compiled shortlisting',D,time.perf_counter()-tt,flush=True)
   (p/f'F335-ORLY85-R74-PHYSICAL-ARITHMETIC-COMPLETION-{limit}.json').write_text(json.dumps(dict(candidate_source='2x7x8_m85_Q_F135-Orly.txt.gz',picked=O,counts=hh,seconds=time.perf_counter()-tt,
    scope='Same crop and all independent rank-two exact ghost fill state pairs modulo identical proportional rows. Arithmetic screening estimates; only a subsequent matched tape replay supports actual ledger claims.'),indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))
