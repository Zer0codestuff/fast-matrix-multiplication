"""Re-optimize all rational A/B paired 2-level flags of exact non-gauge r45 transfer charts."""
from pathlib import Path
from itertools import product,combinations,permutations
from collections import Counter
import json,time,subprocess
from sympy import Matrix
from flint import fmpq_mat,fmpq
from F123_r45_exact_singleton_atlas import spaces
from F40_cross_group_rank_substitution import cols,rows,sha,rankfactor,replay
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read,mask_axis
from five_cut_transport import ROOT
from F107_no_transfer_p7_r25_complete_AB import table
p=Path(__file__).parent

def run():
 J=json.loads((p/'F119-GAUGE-AWARE-MATCHED-PORTFOLIO-cap96.json').read_text())['results'];X=J[0]['source'];Q=tuple(X['shape']);assert Q==(2,4,7)and X['ordinary_orientation']==0;File=X['source'];S0=next(z for z in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if z.get('file')==File);T0=outer_read(Q,S0);T=[tuple(C(V.tolist())for V in U)for U in T0];assert check_q(Q,T);W=[next(x for x in z[0].entries()if x)for z in T];N=[Z[0]/W[i]for i,Z in enumerate(T)]
 P=table();tbl=' '.join(map(str,P.values()));tm=time.perf_counter();D=[];menu={}
 V=json.loads((p/'F155-R45-R6-SHARED-MISSING-RAY-CERTIFICATE.json').read_text())['best'];Q0=J[0];GG=C(V['G']);GI=GG.inv();T=[(A0,B*GG,GI*C0)for A0,B,C0 in T];assert check_q(Q,T)
 for Z in [Q0]:
   X=Z['source'];Cut=tuple(V['cut']);r=len(Cut);k0=(Cut, 0);G=X['group_tags'];sz=tuple(map(len,G));M=dict(after=V['hist'])
   if k0 not in menu:
      A=[];ch=[]
      for gi,g in enumerate(G):
        toM=lambda A:Matrix([[str(x) for x in u]for u in A.tolist()])
        Bs=[toM(T[i][1])for i in g];Cs=[toM(T[i][2])for i in g]
        v=toM(N[g[0]]);A.append((v,Matrix.hstack(*Bs),Matrix.vstack(*Cs)))
      R=[]
      for k in range(2):
         X0=[]
         for a,b,c in A:
            R0=[Matrix.eye(x)for x in Q];R0[k]=a if k==0 else b;R0[(k+2)%3]=c if k==0 else a;X0.append(R0)
         P0,st=mask_axis(X0,k);R.append(P0);print('exact no-transfer masks for F156',Cut,k,[len(z)for z in P0],st,flush=True)
      menu[k0]=R,ch
   R,ch=menu[k0]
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
               for z,G0 in R[i][k]: A.setdefault(tuple(s if z>>j&1 else l for j in range(len(G))),([l]*k+[s]*(b-k),G0,z))
      return A
   d=Q[2];results=[];limit=44982
   for dims in permutations(Z['actual_shape']):
      A,B=axes(dims[0],0),axes(dims[1],1)
      if not A or not B:continue
      K=[]
      for q in range(1,(dims[2]-1)//d+1):
         h0=dims[2]-q*d
         if h0%r:continue
         h=h0//r;C3=tuple(q*a+h*b for a,b in zip(sz,M['after'],strict=True));K.append((C3,q,h))
      if not K:continue
      A0=list(A);B0=list(B);L0=[x[0]for x in K]
      T1='\n'.join([f'{len(A0)} {len(B0)} {len(L0)} 97 {len(G)} {limit}',tbl,*[' '.join(map(str,l))for l in A0+B0+L0]])
      w,i,j,k,pairs,cases=map(int,subprocess.check_output([p/'F127_q_price_kernel.run'],input=T1,text=True).split())
      if k<0:continue
      V=dict(shape=dims,rank=w,Awidths=A[A0[i]],Bwidths=B[B0[j]],Cbase=K[k][1],Ctail=K[k][2],leaves=list(zip(A0[i],B0[j],L0[k],strict=True)),chart=Cut,groups=ch,same_C_profile_verified=True,old=Z['old'],original=Z['rank'],cases=cases)
      results.append(V);print({a:b for a,b in V.items()if a not in ('groups','leaves')},flush=True)
   D.append(dict(target=Z['actual_shape'],after=Z['rank'],old=Z['old'],results=results))
 (p/'F159-R45-F156-NO-TRANSFER-AB-PRICE.json').write_text(json.dumps(dict(source=File,seconds=time.perf_counter()-tm,results=D,scope='same F156 r=6 C gauge, independent rational A/B gauge masks and all two-level widths; reprice all compatible C base/tail widths at fixed high subspace and six target permutations. Not general C freedom.'),indent=2)+'\n')
if __name__=='__main__':run()
