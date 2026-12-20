"""Reweight and compile sparse controls in the full certified A9/C3 Orly chart."""
from flint import fmpq as Q,fmpq_mat as M
from F258_stock_arithmetic_exact_beam import get
from F460_orly74_A_locked_extra_coincidences import chart,conv
from F382_orly74_mixed_pole_first_saturation_jets import matdyad
from F40_cross_group_rank_substitution import cols,rows,ys
from F298_stock_orly74_matched_weighted_adjoint_beam import score
from F272_weighted_stock_best_adjoint import run as compiler
from F317_orly74_native_oriented_weighted_compiler import oriented
from F176_full_tensor_nine_columns_cross_group import unpack
from F04_materialize_grouped_outer import put
from F318_double_axis_crop_full_B_border_completion import put_exact
from itertools import product,combinations
from random import Random
from pathlib import Path
import gzip,json,time,sys,os

def run(seed,extra,top):
 t=time.perf_counter();J=json.load(gzip.open('F458-ORLY74-A-LOCKED-EXACT-14-DIMENSIONAL-WITNESS.json.gz','rt'));q,T=get(J['source']);A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);D=12;AV=conv(J['A_directions']);CV=conv(J['C_directions']);g,h=J['packet'];goal=matdyad(A,C)*M(B);R=Random(seed);S=[];Seen=set()
 J0=J['pivot_rows'];zero=[Q(0)]*D
 Xs=[zero]
 for i in range(D):
  for a in map(Q,('-2','-1','-1/2','1/2','1','2')):
   V=zero[:];V[i]=a;Xs.append(V)
 for i,j in combinations(range(D),2):
  for a,b in product(map(Q,('-1','-1/2','1/2','1')),repeat=2):
   V=zero[:];V[i]=a;V[j]=b;Xs.append(V)
 for _ in range(extra):
  V=zero[:]
  for i in R.sample(list(range(D)),R.randint(3,6)):V[i]=Q(R.choice(('-2','-1','-1/2','1/2','1','2')))
  Xs.append(V)
 def cheap(G):
  cnt=0;bad=0;unique=0
  for k in range(3):
   P=set()
   for U in G:
    L=U[k];Z=[v for v in L if v]
    if not Z:return (999999,999999,999999)
    C=min(set(map(abs,Z)),key=lambda w:(sum(abs(r)!=w for r in Z),abs(w.numerator)+w.denominator))
    bad+=sum(abs(w)!=C for w in Z);cnt+=len(Z)-1
    P.add(tuple(w/C for w in L))
   unique+=len(P)
  return cnt+bad,bad,unique
 for i,V in enumerate(Xs):
  if tuple(V)in Seen:continue
  Seen.add(tuple(V));AX=chart(A,AV,V[:9]);CX=chart(C,CV,V[9:]);P0=matdyad(AX,CX);K0=rows(P0,J0);I0=J0
  if not K0.det():
   I0=ys(P0.transpose())
   if len(I0)<n:continue
   K0=rows(P0,I0)
  BX=(K0.inv()*rows(goal,I0)).tolist()
  if P0*M(BX)!=goal:continue
  for a,b in [(0,0),(1,0),(-1,0),(0,1),(0,-1),(-1,1),(1,-1)]:
   if not a and not b:Z=[[u,v,w]for u,v,w in zip(AX,BX,CX,strict=True)]
   else:
    # B' = B H; C' = C H^{-T}, in two-vector column convention.
    H=M([[1,a],[b,1]]);HI=H.inv();B1=M([BX[g],BX[h]]).transpose()*H;C1=M([CX[g],CX[h]]).transpose()*HI.transpose();Z=[[u,v,w]for u,v,w in zip(AX,BX,CX,strict=True)]
    for k,j in enumerate((g,h)):Z[j][1]=B1.transpose().tolist()[k];Z[j][2]=C1.transpose().tolist()[k]
   C0=cheap(Z);ident=(tuple(map(str,V)),a,b);S.append((C0,ident,Z))
  if i%50==0:
   S.sort(key=lambda t:(t[0],t[1]));S=S[:100]
   print(i,len(Seen),S[0][:2],time.perf_counter()-t,flush=True)
 S.sort(key=lambda t:(t[0],t[1]));U=[]
 for i,(p,(V,a,b),T) in enumerate(S[:40]):
  f=f'2x6x8_m74_Q_F482-candidate-{i}.txt.gz';sh=put_exact(q,T,f);q1,P1=oriented(f);Z=unpack(q1,P1);s=score([tuple(U.entries()for U in V)for V in Z])[0]
  U.append((sum(s),s[1],s[0],i,f,V,a,b))
 print('best approximate',sorted(U)[:top],flush=True);W=[]
 for j,rec in enumerate(sorted(U)[:top]):
  q1,Q1=oriented(rec[4]);f=f'2x8x6_m74_Q_F482-native-{j}.txt.gz';sha=put(Path(f),q1,74,iter(Q1));W.append((f,sha,rec))
 os.environ['F272_OUTPUT']=f'F482-ORLY74-ARITHMETIC-TAPES-seed{seed}.json';compiler(3000,[w[0]for w in W])
 out=dict(source=J['source'],seen=len(Seen),screens=sorted(U),run=W,file=os.environ['F272_OUTPUT'],scope='Finite arithmetic respecialization with fixed rank74. Products and additive operations counted separately.')
 open(f'F482-ORLY74-ARITHMETIC-SHAPES-seed{seed}.json','w').write(json.dumps(out,separators=(',',':'),default=int)+'\n')
if __name__=='__main__':run(*map(int,sys.argv[1:]))
