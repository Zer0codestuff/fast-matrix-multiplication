"""Detect exact full-matrix equivalence of literal-band transfers with a one-sided C shear."""
from pathlib import Path
from itertools import product
from collections import defaultdict, Counter
from flint import fmpq_mat,fmpq
from F98_exceptional_receiver_cancel import E
from F40_cross_group_rank_substitution import cols,rows,try_column,sha,replay
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
import json,sys,time
p=Path(__file__).parent

def mat(L,R):return fmpq_mat([[x*y for y in R]for x in L])
def zero(A):return not any(A.entries())

def run(nc):
 J=json.loads((p/'F112-PUBLIC-TRANSFER-PROFILE-DOMINANCE-n12.json').read_text())['all'];DB={z['file']:z for z in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if z.get('file')};D={};R=[];tm=time.perf_counter();count=Counter()
 for Sd in J[:nc]:
   Z=Sd['translated'];q=tuple(Z['shape']);file=Z['source'];h=Z.get('ordinary_orientation',Z.get('native_rotation'));cut=Z['cut'];r=len(cut);s=q[2];outside=[j for j in range(s)if j not in cut];G=Z.get('group_tags')or Z['groups'];M=Z['move'];dims=(q[1]*r,q[0]*r);g0=len(G);N=dims[0]*dims[1];tgt=[fmpq_mat(*dims)for j in range(g0)];T=C(M['raw']);tgt[M['pivot']]-=T
   for j,c in M.get('relation',M.get('receivers')):tgt[j]+=fmpq(str(c))*T
   v=fmpq_mat([[z]for Q in tgt for z in Q.entries()]);
   if (file,h)not in D:
     q0=q[-h:]+q[:-h]if h else q;T0=[tuple(C(V.tolist())for V in W)for W in outer_read(q0,DB[file])];assert check_q(q0,T0);A=[W[h:]+W[:h]for W in T0];S=[next(x for x in U[0].entries()if x)for U in A];D[file,h]=A,S
   A,S=D[file,h];B=[cols(T[1],cut).entries()for T in A];C0=[rows(T[2],cut).entries()for T in A];opts=[]
   for side in range(2):
      H=[];Ind=[]
      for i,j in product(range(r),outside):
         Q=[];Ind.append((i,j));
         for G0 in G:
            c=fmpq_mat(*dims)
            for k in G0:
               if not side:
                  X0=[A[k][1][a,j]if w==i else fmpq(0) for a,w in product(range(q[1]),range(r))];c+=S[k]*mat(X0,C0[k])
               else:
                  Y0=[A[k][2][j,a]if w==i else fmpq(0) for w,a in product(range(r),range(q[0]))];c+=S[k]*mat(B[k],Y0)
            Q+=c.entries()
         H.append(Q)
      if not H:continue
      F0=fmpq_mat(list(zip(*H,strict=True)));z=try_column(F0,v)
      if z is None:continue
      r0=fmpq_mat(len(H),1);coeff=[];U=E(s)
      for k,c0 in z:
         i,j=Ind[k];r0[k,0]=c0;coeff.append((cut[i],j,str(c0)));
         if not side:U[j,cut[i]]+=c0
         else:U[cut[i],j]-=c0
      assert F0*r0==v and U.det()==1;V=U.inv();M0=[];M1=[]
      for H0 in G:
        Q0=fmpq_mat(*dims);Q1=fmpq_mat(*dims)
        for k in H0:
            A0=cols(A[k][1]*U,cut).entries();W0=rows(V*A[k][2],cut).entries();Q0+=S[k]*mat(B[k],C0[k]);Q1+=S[k]*mat(A0,W0)
        M0.append(Q0);M1.append(Q1)
      assert all(a-b==x for a,b,x in zip(M1,M0,tgt,strict=True));opts.append(dict(side=side,parameters=coeff,gauge=sha(U)))
   R0=dict(fixture=Sd['original_fixture'],method=Sd['method'],source=file,shape=q,cut=cut,exact_equivalent=opts);R.append(R0);count[bool(opts)]+=1
   if opts:print('recognized gauge orbit',file,cut,Sd['method'],Sd['original_fixture'],opts[0]['parameters'],flush=True)
 O=dict(tested=len(R),recognized=count[True],not_recognized=count[False],scope='full group matrix equalities in a one-sided C shear; not a rank impossibility result when absent',seconds=time.perf_counter()-tm,fixtures=R);(p/f'F118-EXACT-ONE-SIDED-SHEAR-ORBIT-CLASSIFICATION-n{nc}.json').write_text(json.dumps(O,indent=2)+'\n');print({k:v if k!='fixtures'else len(v)for k,v in O.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
