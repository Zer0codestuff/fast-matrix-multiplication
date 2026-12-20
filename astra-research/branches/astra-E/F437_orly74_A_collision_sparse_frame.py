"""Find arithmetically sparse exact specialization of the regular 4D A collision."""
from flint import fmpq as Q,fmpq_mat as M,fmpq_mpoly_ctx
from F258_stock_arithmetic_exact_beam import get
from F382_orly74_mixed_pole_first_saturation_jets import matdyad
from F40_cross_group_rank_substitution import cols,rows,ys
from F318_double_axis_crop_full_B_border_completion import put_exact
from F299_stock_268_oblique_crop_completion import canonical
from itertools import product
import json,gzip,sys,time

def run():
 t0=time.perf_counter();J=json.load(gzip.open('F411-ORLY74-EXACT-10-PARAMETER-CHART-carrier1.json.gz','rt'));V=json.load(open('F419-ORLY74-A-COLLISION-FIXED-QUOTIENT.json'));q,T=get(J['source']);A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);g,h=33,49
 W=[[[Q(w)for w in V]for V in U]for U in J['A_directions']];d=len(W)
 x=list(map(Q,V['parameter_point']));N=M([list(map(Q,v))for v in V['parameter_basis']]);I=J['known_pivots'];goal=matdyad(A,C)*M(B)
 CT=fmpq_mpoly_ctx.get(tuple(f'x{i}'for i in range(d)));Z=CT.constant(0);den=CT.from_dict({tuple(k):Q(w)for *k,w in J['denominator']});D0=[u for u,e in den.factor()[1]]
 vals=[Q(w)for w in (0,-1,1,-2,2,'-1/2','1/2','-3/2','3/2')];n0=N.ncols();R=[]
 for U in product(vals,repeat=n0):
   z=[v+sum(N[i,j]*w for j,w in enumerate(U)if w)for i,v in enumerate(x)]
   if not all(H(*z)for H in D0):continue
   A1=[[a0+sum(h0*R[t][k]for R,h0 in zip(W,z,strict=True)if h0)for k,a0 in enumerate(S)]for t,S in enumerate(A)]
   assert A1[g]==A1[h]
   cost=sum(bool(w)for G in A1 for w in G);maxbits=sum(int(abs(w.numerator)).bit_length()+int(w.denominator).bit_length()for G in A1 for w in G if w)
   R.append((cost,maxbits,z,A1))
 R.sort(key=lambda t:(t[0],t[1]));best=None;arr=[]
 for cost,_,z,A0 in R[:128]:
   F=matdyad(A0,C);N0=rows(F,I);assert N0.det()
   B0=N0.inv()*rows(goal,I);assert F*B0==goal
   O=[];bits=0;wt=0;nn=0
   for a,b,c in zip(A0,B0.tolist(),C,strict=True):
      a,x=canonical(a);b,y=canonical(b);c,w=canonical(c);assert a and b and c;c=[v*x*y*w for v in c];mu=max(max(abs(int(v.numerator)).bit_length()+int(v.denominator).bit_length()for v in W0 if v)for W0 in (a,b,c));bits=max(bits,mu);wt+=sum(abs(int(v.numerator)).bit_length()+int(v.denominator).bit_length()for W0 in (a,b,c)for v in W0 if v);nn+=sum(bool(v)for W0 in (a,b,c)for v in W0);O.append((a,b,c))
   value=(bits,nn,wt)
   if best is None or value<best:
      best=value;f=f'2x6x8_m74_Q_F437-A-collision-small-{len(arr)}.txt.gz';sh=put_exact(q,O,f);r=dict(file=f,sha=sh,score=best,A_parameters=list(map(str,z)));arr.append(r);print('best',r,time.perf_counter()-t0,flush=True)
 out=dict(accepted=len(R),verified=min(128,len(R)),rank=74,archives=arr);print(out,flush=True);open('F437-ORLY74-A-COLLISION-SMALL-FRAME.json','w').write(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':run()
