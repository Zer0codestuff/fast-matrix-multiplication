"""Exact support/price scan of one F106 transfer under all rational AB flags and ordered widths."""
from pathlib import Path
from itertools import product,permutations
from collections import defaultdict
from flint import fmpq_mat,fmpq
import json,sys,time
import numpy as np
from F107_no_transfer_p7_r25_complete_AB import masks,table,first_nonzero
from F40_cross_group_rank_substitution import cols,rows,rankfactor,replay,sha
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
p=Path(__file__).parent

def run():
 J=json.loads((p/'F98-PUBLIC-CATALOG-DESIGNATED-RECEIVER-n12.json').read_text())['wins'][49];Q=(2,2,7);File=J['source'];S0=next(z for z in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if z.get('file')==File);T=[tuple(C(V.tolist())for V in U)for U in outer_read(Q,S0)];assert check_q(Q,T);W=[first_nonzero(z[0].entries())for z in T];G=J['group_tags'];M=J['move'];r=len(J['cut']);sz=tuple(map(len,G));R0=[]
 for A in G:
    x=fmpq_mat(2*r,2*r)
    for i in A:
        v0=cols(T[i][1],J['cut']).entries();w0=rows(T[i][2],J['cut']).entries();x+=fmpq_mat([[W[i]*u*v for v in w0]for u in v0]);
    R0.append(x)
 P=C(M['raw']);R=R0.copy();R[M['pivot']]-=P
 for j,c in M['relation']:R[j]+=fmpq(str(c))*P
 U=fmpq_mat([[(T[A[0]][0]/W[A[0]]).entries()[j]for A in G]for j in range(4)]);replay(U,R0,R);Z=[x.rank()for x in R];assert Z==M['after'];H=[A.copy()for A in G];T1=T.copy()
 for a,(L,C0) in enumerate(map(rankfactor,R)):
    for k in range(L.ncols()):
       v=fmpq_mat(2,7);w=fmpq_mat(7,2)
       for i,h in product(range(2),range(r)):
          c=J['cut'][h];v[i,c]=L[i*r+h,k];w[c,i]=C0[k,2*h+i]
       H[a].append(len(T1));T1.append((T[G[a][0]][0]/W[G[a][0]],v,w))
 AA=masks(T1,H,0);BB=masks(T1,H,1);print('after-move exact AB masks',list(AA),list(BB),flush=True);T0=table();D0=np.zeros((97,97,97),dtype=np.int32)
 for h,v in T0.items():
   for q in set(permutations(h)):D0[q]=v
 Ans=[]
 for shape in ((92,94,78),(78,94,92),(92,78,94),(96,96,81),(48,48,37),(56,56,43)):
  a,b,h=shape;A=[];B=[];Chart=[]
  for av,bv in product(range(1,a//2+1),range(1,b//2+1)):
   for ma,mb in product(AA,BB):
      A.append([av if ma>>j&1 else a-av for j in range(len(G))]);B.append([bv if mb>>j&1 else b-bv for j in range(len(G))]);Chart.append((av,bv,ma,mb))
  A=np.asarray(A,dtype=np.intp);B=np.asarray(B,dtype=np.intp);best=None
  for q in range(1,(h-1)//7+1):
   if (h-7*q)%r:continue
   d=(h-7*q)//r;C3=np.asarray([q*g+d*z for g,z in zip(sz,Z,strict=True)]);S=D0[A,B,C3].sum(axis=1);k=int(S.argmin());av,bv,ma,mb=Chart[k];v=int(S[k]);
   if best is not None and best['rank']<=v:continue
   best=dict(shape=shape,rank=v,A_widths=[a-av,av],B_widths=[b-bv,bv],C_widths=[q+d if j in J['cut']else q for j in range(7)],leaves=[(int(u),int(w),int(z),int(D0[u,w,z]))for u,w,z in zip(A[k],B[k],C3,strict=True)],gauges=[AA[ma],BB[mb]],A_mask=ma,B_mask=mb,C_mask=J['cut'])
  if best:Ans.append(best);print(best,flush=True)
 (p/'F110-F106-EXACT-POST-TRANSFER-ALL-AB-REPRICE.json').write_text(json.dumps(dict(source=File,q=Q,profile=Z,scope='same F106 fixed C transfer, all aligned AB rational gauge masks and legal widths, explicit post-transfer support',result=Ans),indent=2)+'\n')
if __name__=='__main__':run()
