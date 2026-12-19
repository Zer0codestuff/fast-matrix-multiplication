"""Independent finite no-transfer control: public Perminov r45, all coordinate C bands and exact elementary shears."""
from pathlib import Path
from itertools import product,combinations,permutations
from collections import defaultdict, Counter
from fractions import Fraction as F
from flint import fmpq_mat,fmpq,nmod_mat
from sympy import Matrix
import numpy as np
import json,sys,time,subprocess
from F107_no_transfer_p7_r25_complete_AB import table,first_nonzero,mf
from F98_exceptional_receiver_cancel import E
from F40_cross_group_rank_substitution import cols,rows,sha
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read,mask_axis
from five_cut_transport import ROOT
from F120_exact_singleton_kill_cover import matrix
p=Path(__file__).parent
def run():
 J=[z for z in json.loads((p/'F151-EXTENDED-CUMULATIVE-PORTFOLIO-cap96.json').read_text())['results']if tuple(z['actual_shape']) in ((12,84,78),(12,72,80),(12,80,68))];X=J[0]['source'];Q0=tuple(X['shape']);assert Q0==(2,4,7)and X['ordinary_orientation']==0;File=X['source'];S0=next(z for z in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if z.get('file')==File);T0=outer_read(Q0,S0);T=[tuple(C(V.tolist())for V in U)for U in T0];assert check_q(Q0,T);tm=time.perf_counter();D0=np.zeros((97,97,97),dtype=np.int32)
 for h,v in table().items():
   for q in set(permutations(h)):D0[q]=v
 result=[dict(shape=z['actual_shape'],after=z['rank'],old=z['old'],best=None,orientation_matches=[])for z in J]
 widths=((1,-1,2,-2,F(1,2),F(-1,2)))
 for shift in [int(sys.argv[1])]:
   Q=Q0[shift:]+Q0[:shift];S=[U[shift:]+U[:shift]for U in T];Y=[U[shift:]+U[:shift]for U in T0];W=[first_nonzero(z[0].entries())for z in S];d=Q[2];prime=65521;PA=[]
   P=defaultdict(list)
   for i,z in enumerate(S):P[tuple(x/W[i]for x in z[0].entries())].append(i)
   G=list(P.values());sz=tuple(map(len,G))
   for a in range(2):
      Axis=[]
      if Q[a]>4:
        C0=[]
        for r in range(Q[a]):
          rr={}
          for w in combinations(range(Q[a]),r):
            W0=[i for i in range(Q[a])if i not in w];k=(a+2)%3
            q=sum(1<<j for j,L in enumerate(G) if not w or all(not any(Y[t][a][x,y]for x in w for y in range(Y[t][a].cols)) for t in L) or all(not any(Y[t][k][y,x]for x in w for y in range(Y[t][k].rows)) for t in L))
            X0=Matrix.eye(Q[a])[:,[*w,*W0]]
            rr.setdefault(q,[[str(v)for v in R]for R in X0.tolist()])
          C0.append(list(rr.items()))
        PA.append(C0);print('AB',shift,a,'literal',[len(z)for z in C0],flush=True);continue
      for A in G:
         U=[Matrix.eye(x)for x in Q];U[a]=Matrix.hstack(*(Y[j][a]for j in A));k=(a+2)%3;U[k]=Matrix.vstack(*(Y[j][k]for j in A));Axis.append(U)
      R,m=mask_axis(Axis,a);PA.append(R);print('AB',shift,a,'arbitrary Q',[len(z)for z in R],m,flush=True)
   B0=[[mf(x)for x in Z[1].entries()]for Z in S];C0=[[mf(x)for x in Z[2].entries()]for Z in S];W0=[mf(w)for w in W];V=defaultdict(list);cases=0
   cut=[H for r in range(1,d) for H in combinations(range(d),r)]
   for H in cut+[tuple(range(d))]:
     pass
   for G0 in [None]+[(i,j,str(h))for i,j in product(range(d),repeat=2)if i!=j for h in widths]:
      B=[x[:]for x in B0];R=[x[:]for x in C0]
      if G0:
         i,j,h=G0;z=mf(fmpq(h));
         for A in B:
            for a in range(Q[1]):A[a*d+j]=(A[a*d+j]+z*A[a*d+i])%prime
         for A in R:
            for a in range(Q[0]):A[Q[0]*i+a]=(A[Q[0]*i+a]-z*A[Q[0]*j+a])%prime
      for H in cut:
         k=len(H);R0=[];cases+=1
         for A in G:
            U=[[B[i][j*d+a]for j in range(Q[1])for a in H]for i in A];V0=[[R[i][a*Q[0]+j]for a in H for j in range(Q[0])]for i in A];w=[W0[i]for i in A]
            if len(A)==1:
               R0.append(int(any(U[0]) and any(V0[0])));continue
            T1=[[sum(t*U[z][i]*V0[z][j]for z,t in enumerate(w))%prime for j in range(Q[0]*k)]for i in range(Q[1]*k)];R0.append(nmod_mat(T1,prime).rank())
         Z=V[k,tuple(R0)];
         if len(Z)<20:Z.append((G0,H))
   print('C benchmark',shift,Q,cases,len(V),flush=True);tbl=' '.join(map(str,table().values()))
   def axes(total,i):
      b=Q[i];A={}
      for k in range(b):
         for s in range(1,total//b+1):
            if not k:
               if total!=b*s:continue
               B=range(s,s+1)
            else:
               r=total-s*(b-k)
               if r%k or r//k<=s:continue
               B=range(r//k,r//k+1)
            for l in B:
               for z,G0 in PA[i][k]: A.setdefault(tuple(s if z>>j&1 else l for j in range(len(G))),([l]*k+[s]*(b-k),G0,z))
      return A
   for L in result:
      for shape in [tuple(L['shape'])]:
         a,b,c=shape;A=axes(a,0);B=axes(b,1);N=len(A)*len(B)
         if not N:continue
         print('target',L['shape'],shape,shift,len(A),len(B),flush=True)
         A0=list(A);B0=list(B);C0={}
         for (r,pr),Att in V.items():
          for q in range((c-1)//d+1):
            if (c-d*q)%r:continue
            h=(c-d*q)//r;C3=tuple(q*s+h*z for s,z in zip(sz,pr,strict=True));
            if max(C3)>96:continue
            C0.setdefault(C3,[]).append((r,pr,q,h,Att))
         if not C0:continue
         L0=list(C0);prior=L['old']
         bestC=L['best'];prior=min(prior,bestC['rank'])if bestC else prior
         T0='\n'.join([f'{len(A0)} {len(B0)} {len(L0)} 97 {len(G)} {prior}',tbl,*[' '.join(map(str,l))for l in A0+B0+L0]])
         v,i,j,k,pairs,cases=map(int,subprocess.check_output([p/'F127_q_price_kernel.run'],input=T0,text=True).split())
         print('score',shift,shape,v,i,j,k,pairs,cases,flush=True)
         if k<0:continue
         C3=L0[k];x0=[(v,(i,j),r,pr,q,h,Att,C3)for r,pr,q,h,Att in C0[C3]]
         hit=None
         for v,(i,j),r,pr,q,h,Att,C3 in x0:
            for G0,H in Att:
               Cg=E(d)
               if G0:
                   g,j0,z=G0;Cg[g,j0]=fmpq(z)
               CI=Cg.inv();M=matrix(S,cols(Cg,H),rows(CI,H),G,W)
               if tuple(t.rank()for t in M)!=pr:continue
               hit=dict(shape=shape,shift=shift,rank=v,A=A[A0[i]],B=B[B0[j]],C=sha(Cg),C_wide=H,base=q,high=h,leaf_shapes=list(zip(A0[i],B0[j],C3,strict=True)),rank_profile=pr,importance='exact no-transfer control over stated finite C; modulo lower attained');break
            if hit:break
         if hit is None:hit=dict(shape=shape,shift=shift,lower_only=v)
         L['orientation_matches'].append(hit)
         if 'rank'in hit and (L['best']is None or hit['rank']<L['best']['rank']):L['best']=hit
         print(L['shape'],L['after'],shape,shift,hit.get('rank'),hit.get('lower_only'),flush=True)
   (p/'F167-ALT-SHAPES-NATIVE-STRONGER-CONTROLS-PARTIAL.json').write_text(json.dumps(result,indent=2)+'\n')
 R=dict(source=File,cap=96,no_transfer_results=result,seconds=time.perf_counter()-tm,scope='same r45 outer and common-A packing across 3 cyclic rotations, arbitrary A/B paired flags if axis<=4 (literal two-level if >4), all positive 2-level A/B widths, independent C cutoff positive or zero baseline; identity and every single rational elementary shear ±1/2,1,2. Leaf prices D homogeneous cap96; rigorous modular lower seen only as exact rank when attained. Not all rational C, all possible nonlinear groupings, or global bound.');(p/f'F167-ALT-SHAPES-NATIVE-STRONGER-CONTROLS-orientation{sys.argv[1]}.json').write_text(json.dumps(R,indent=2)+'\n')
 print([(z['shape'],z['after'],z['best']['rank'] if z['best'] else None)for z in result],flush=True)
if __name__=='__main__':run()
