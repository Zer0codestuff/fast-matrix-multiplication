"""Matched two-level rational A,B gauges and finite C shears for F113-r27 source."""
from pathlib import Path
from itertools import product,combinations,permutations
from collections import defaultdict, Counter
from fractions import Fraction as F
from flint import fmpq_mat,fmpq,nmod_mat
from sympy import Matrix
import numpy as np
import json,sys,time
from F107_no_transfer_p7_r25_complete_AB import table,first_nonzero,mf
from F98_exceptional_receiver_cancel import E
from F40_cross_group_rank_substitution import cols,rows,sha
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read,mask_axis
from five_cut_transport import ROOT
p=Path(__file__).parent

def run(nc):
 J=json.loads((p/'F113-PUBLIC-CUT-MATCHED-PORTFOLIO-cap96.json').read_text())['results'][nc];X=J['source'];Q=tuple(X['shape']);assert Q==(2,3,5)and X['ordinary_orientation']==0;File=X['source'];S0=next(z for z in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if z.get('file')==File);T0=outer_read(Q,S0);T=[tuple(C(V.tolist())for V in U)for U in T0];assert check_q(Q,T);W=[first_nonzero(z[0].entries())for z in T];G=X['group_tags'];sz=tuple(map(len,G));d=Q[2];prime=65521;tt=time.perf_counter();PA=[]
 for a in range(2):
    Axis=[]
    for A in G:
       U=[Matrix.eye(x)for x in Q];U[a]=Matrix.hstack(*(T0[j][a]for j in A));k=(a+2)%3;U[k]=Matrix.vstack(*(T0[j][k]for j in A));Axis.append(U)
    R,m=mask_axis(Axis,a);PA.append(R);print(a,[len(z)for z in R],m,flush=True)
 B0=[[mf(x)for x in Z[1].entries()]for Z in T];C0=[[mf(x)for x in Z[2].entries()]for Z in T];W0=[mf(w)for w in W];V=defaultdict(list);cases=0
 for G0 in [None]+[(i,j,str(h))for i,j in product(range(d),repeat=2)if i!=j for h in (1,-1,2,-2,F(1,2),F(-1,2))]:
    B=[x[:]for x in B0];R=[x[:]for x in C0]
    if G0:
       i,j,h=G0;z=mf(fmpq(h));
       for A in B:
          for a in range(Q[1]):A[a*d+j]=(A[a*d+j]+z*A[a*d+i])%prime
       for A in R:
          for a in range(Q[0]):A[Q[0]*i+a]=(A[Q[0]*i+a]-z*A[Q[0]*j+a])%prime
    for k in range(1,d):
       for H in combinations(range(d),k):
          R0=[];cases+=1
          for A in G:
             U=[[B[i][j*d+a]for j in range(Q[1])for a in H]for i in A];V0=[[R[i][a*Q[0]+j]for a in H for j in range(Q[0])]for i in A];w=[W0[i]for i in A];T1=[[sum(t*U[z][i]*V0[z][j]for z,t in enumerate(w))%prime for j in range(Q[0]*k)]for i in range(Q[1]*k)];R0.append(nmod_mat(T1,prime).rank())
          S=V[k,tuple(R0)];
          if len(S)<35:S.append((G0,H))
 print('C exact finite candidates',cases,'distinct rank vectors',len(V),flush=True);T1=table();D0=np.zeros((97,97,97),dtype=np.int32)
 for h,v in T1.items():
   for q in set(permutations(h)):D0[q]=v
 assert np.min(np.diff(D0[:,1:,1:],axis=2))>=0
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
 out=[]
 for shape in permutations(J['actual_shape']):
    a,b,c=shape;A=axes(a,0);B=axes(b,1);N=len(A)*len(B)
    if not N:continue
    A0=list(A);B0=list(B);A1=np.asarray(A0,dtype=np.intp);B1=np.asarray(B0,dtype=np.intp);Book={};score=10**100;x0=[]
    for (r,pr),Att in V.items():
      for q in range(1,(c-1)//d+1):
         if (c-d*q)%r:continue
         h=(c-d*q)//r;C3=tuple(q*s+h*z for s,z in zip(sz,pr,strict=True));
         if max(C3)>96:continue
         if C3 not in Book:
            R=D0[A1[:,None,:],B1[None,:,:],np.asarray(C3,dtype=np.intp)].sum(axis=2);k=int(R.argmin());Book[C3]=int(R.ravel()[k]),divmod(k,len(B))
         v,K=Book[C3];
         if v<score:score=v;x0=[]
         if v==score:x0.append((v,K,r,pr,q,h,Att,C3))
    hit=None
    for v,(i,j),r,pr,q,h,Att,C3 in x0:
      for G0,H in Att:
         Cg=E(d)
         if G0:
            g,j0,z=G0;Cg[g,j0]=fmpq(z)
         CI=Cg.inv();C0=[S[1]*Cg for S in T];C1=[CI*S[2]for S in T];L=[]
         for Z in G:
            M=fmpq_mat(Q[1]*r,Q[0]*r)
            for k in Z:
               a0=cols(C0[k],list(H)).entries();b0=rows(C1[k],list(H)).entries();M+=fmpq_mat([[W[k]*x*y for y in b0]for x in a0]);
            L.append(M.rank())
         if tuple(L)!=pr:continue
         hit=dict(shape=shape,rank=v,arbitrary_AB_gauge_masks=True,A=B.get(())if False else A[A0[i]],B=B[B0[j]],C=sha(Cg),C_wide=H,base=q,high=h,leaf_shapes=list(zip(A0[i],B0[j],C3,strict=True)),rank_profile=pr,importance='exact no-transfer control over stated finite C; modulo lower attained');break
      if hit:break
    if hit is None:hit=dict(shape=shape,lower_only=score)
    out.append(hit);print(hit,flush=True)
 R=dict(source=File,after_price=J['rank'],all_nonnegative_term_clip_baseline_c_gauges=cases,rank_profiles=len(V),prior_lit=J['old'],scoped_best_no_transfer=min(z.get('rank',10**50)for z in out),cases=out,seconds=time.perf_counter()-tt,scope='same common-A packing and true no-transfer two-sided contraction; all rational AB paired flags, two levels; exact finite C one shear and all nonempty literal cuts; no assertion over arbitrary C gauges or q=0');(p/f'F116-F113-VARIANT-{nc}-STRONGER-CONTROL.json').write_text(json.dumps(R,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]))
