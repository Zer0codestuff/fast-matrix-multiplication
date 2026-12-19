"""Small exact all-GL(Q) non-equivalence witnesses for three leading residual r45 transfer profiles."""
from pathlib import Path
from itertools import product,combinations
from flint import fmpq_mat
from F120_exact_singleton_kill_cover import mat,R
from F40_cross_group_rank_substitution import cols,rows,sha,replay
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
import json,time
p=Path(__file__).parent
def run():
 J=json.loads((p/'F112-PUBLIC-TRANSFER-PROFILE-DOMINANCE-n12.json').read_text());DB={z['file']:z for z in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if z.get('file')};D={};R0=[];tm=time.perf_counter()
 for i in [31,33,34]:
   Sd=J['survivors'][i];Z=Sd['translated'];q=tuple(Z['shape']);file=Z['source'];h=Z.get('ordinary_orientation',Z.get('native_rotation'));cut=Z['cut'];G=Z.get('group_tags')or Z['groups'];M=Z['move'];d=q[2];r=len(cut)
   if (file,h)not in D:
     q0=q[-h:]+q[:-h]if h else q;T0=[tuple(C(V.tolist())for V in W)for W in outer_read(q0,DB[file])];assert check_q(q0,T0);A=[W[h:]+W[:h]for W in T0];S=[next(x for x in U[0].entries()if x)for U in A];D[file,h]=A,S
   A,S=D[file,h];before=M['before'];after=M['after'];tb=tuple(j for j,g in enumerate(G) if len(g)==1 and after[j]==0)
   def score(L,details=False):
      Z=[]
      for sides in product(range(2),repeat=len(L)):
        u,v=[],[]
        for j,s in zip(L,sides,strict=True):
           k=G[j][0]
           if s==0:u+=A[k][1].tolist()
           else:v+=A[k][2].transpose().tolist()
        u=mat(u,d);v=mat(v,d);xx,yy,zz=u.rank(),v.rank(),(u*v.transpose()).rank();z=d-xx-yy+zz
        if not details and z>=r:return True
        Z.append(dict(sides=list(sides),ranks=[xx,yy,zz],pairing_rank=z))
      return Z if details else False
   U=None
   for k in range(1,len(tb)+1):
      for L in combinations(tb,k):
         if not score(L):U=L;break
      if U:break
   assert U is not None
   W=[]
   for j in U:
      k=G[j][0];W.append(dict(group=j,term=k,newly_zero=before[j]!=0,B=sha(A[k][1]),C_tr=sha(A[k][2].transpose())))
   # Independent exact replay of all high coefficients and matrices.
   M0=[]
   for g in G:
      H0=fmpq_mat(q[1]*r,q[0]*r)
      for j in g:
         a=cols(A[j][1],cut).entries();b=rows(A[j][2],cut).entries()
         H0+=fmpq_mat([[S[j]*x*y for y in b]for x in a])
      M0.append(H0)
   M1=[fmpq_mat(t)for t in M0];delta=C(M['raw']);M1[M['pivot']]-=delta
   for j,c in M['relation']:M1[j]+=C([[c]])[0,0]*delta
   P=[tuple(z/S[g[0]]for z in A[g[0]][0].entries())for g in G];replay(fmpq_mat(list(zip(*P,strict=True))),M0,M1)
   assert [m.rank()for m in M0]==before and [m.rank()for m in M1]==after
   x=dict(fixture=i,raw_fixture=Sd['original_fixture'],source=file,outer_exact_Brent=(q0[0]*q0[1]*q0[2])**2,shape=q,cut=cut,rank_high=r,necessary_singleton_terms=len(tb),minimal_core=W,core_pairing_table=score(U,True),high_tensor_exact=all(M1[j].rank()==0 for j in U),before=before,after=after)
   print(i,'shape',q,'r',r,'minimal obstruction',[(v['group'],v['term'],v['newly_zero'])for v in W],[(t['sides'],t['pairing_rank'])for t in x['core_pairing_table']],flush=True);R0.append(x)
 O=dict(scope='Exact all GL_d(Q) non-reproducibility of specified labeled rank vector (including any componentwise better one), with same high width-count r and grouping; no lower bound for cost at a different rank vector, grouping, layout or r.',proof='For each required singleton slot zero, either BX=0 or YC=0. Stack B matrices on left-zero choices into U and C^T on right-zero choices into V. For left X in ker U and right Y^T in ker V, maximum pairing rank is d-rank U-rank V+rank(U V^T). Must be >=r since YX=I_r. All binary choices for core violate it.',seconds=time.perf_counter()-tm,fixtures=R0);(p/'F122-R45-MINIMAL-ALL-GLQ-PROFILE-OBSTRUCTIONS.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':run()
