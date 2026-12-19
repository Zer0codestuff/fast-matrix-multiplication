"""Exact invariant-subspace certificate for multivariate B-linear rational C pencils."""
from itertools import product,combinations
from collections import Counter,defaultdict
from pathlib import Path
import json,time,sys
from fractions import Fraction
from flint import fmpq_mat,fmpq
from F199_fixed_A_higher_order_lift import prepare
from F40_cross_group_rank_substitution import cols,rows,ys,sha,try_column
from F196_groupwise_row_column_exact_lines import sol,solve_projective
from F68_block_channel_transfer_scout import check_q
from F176_full_tensor_nine_columns_cross_group import unpack
from F04_materialize_grouped_outer import put
from compose_E20_exact_rectangular import pack
from F175_r45_independent_receiver_atlas import p

def join(A):return fmpq_mat([x for r in zip(*[Z.tolist()for Z in A],strict=True)for x in [sum(r,[])]])
def closure(C,M,E):
   K=cols(C,ys(C))
   for j in range(C.nrows()):
      if any(any((F*K).entries())for F in E):return None
      P=join([K]+[X*K for X in M]);I=ys(P)
      if len(I)==K.ncols():return K
      K=cols(P,I)
   raise AssertionError('not stabilized')

def run(path,prime,menu):
    K,T,d,I,VV,S,gg=prepare(path,prime);q=tuple(K['shape']);A,B,C=d;n=len(T);off=B+C
    A0=[U[0].entries()for U in T];B0=[U[1].entries()for U in T]
    U0=fmpq_mat([[A0[g][i]*B0[g][j]for g in range(n)]for i,j in product(range(A),range(B))])
    C0=fmpq_mat([W[2].entries()for W in T]);Q0=U0*C0;choose=ys(U0.transpose());assert len(choose)==n
    O=rows(U0,choose);Oi=O.inv()
    direct=[]
    for a in S:direct.append((f'complement-{a}',cols(VV,[a])))
    for a,b in combinations(S,2):
       for e in (-1,1):direct.append((f'complement-{a}{e:+d}*{b}',cols(VV,[a])+e*cols(VV,[b])))
    if menu>=2:
       for a in range(VV.ncols()):direct.append((f'raw-{a}',cols(VV,[a])))
    ideas=[];ct=Counter();seen=set();start=time.perf_counter();best=n
    for name,X in direct:
       B1=[[X[g*off+i,0]for i in range(B)]for g in range(n)]
       v=next((x for W in B1 for x in W if x),None)
       if v is None:continue
       sig=tuple(tuple(r/v for r in X)for X in B1)
       if sig in seen:continue
       seen.add(sig);ct['tried nonzero distinct directions']+=1
       U1=fmpq_mat([[A0[g][i]*B1[g][j]for g in range(n)]for i,j in product(range(A),range(B))])
       M=Oi*rows(U1,choose);E=U1-U0*M;K0=closure(C0,[M],[E])
       if K0 is None:continue
       ideas.append((name,B1,U1,M,E,K0.ncols()));print('exact individually',name,K0.ncols(),flush=True)
    Kg=[];seen=set();bestcells=[]
    for a in range(len(ideas)):
       H=[a]
       for b in list(range(a+1,len(ideas)))+list(range(a)):
          if not any(j!=b and ideas[j][0]==ideas[b][0]for j in H)and b not in H:
             J=H+[b]
             D0=fmpq_mat([[x for L in ideas[j][1]for x in L]for j in J])
             if D0.rank()!=len(J):continue
             K0=closure(C0,[ideas[i][3]for i in J],[ideas[i][4]for i in J])
             if K0 is not None:H=J
       J=tuple(sorted(H))
       if J not in seen:seen.add(J);bestcells.append(J)
    def try_lambda(ideas0,x,label):
       nonlocal best
       U=U0
       for t,D in zip(x.entries(),ideas0,strict=True):U+=t*D[2]
       ix=ys(U);V=cols(U,ix);iy=ys(V.transpose());C1=rows(V,iy).inv()*rows(Q0,iy)
       if V*C1!=Q0:return dict(fixture=label,parameters=sha(x),consistent=False,dyad_rank=len(ix))
       W=[];C2=C1.tolist()
       for j,g in enumerate(ix):
          Aa=A0[g];Bb=[r+sum(t*D[1][g][k]for t,D in zip(x.entries(),ideas0,strict=True))for k,r in enumerate(B0[g])];Cc=C2[j]
          if all(any(v)for v in [Aa,Bb,Cc]):
             W.append((Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(R)if w}for R in (Aa,Bb,Cc))))
       rank=len(W);Z=dict(fixture=label,parameters=sha(x),consistent=True,dyad_rank=len(ix),rank=rank)
       if rank<best:
          Q,V=pack(q,W);assert check_q(Q,unpack(Q,V))
          z=f'3x3x9_m{rank}_Q_F205-multivariate-B-pencils.txt.gz';Z['archive']=z;Z['raw_sha']=put(p/z,Q,rank,iter(V));best=rank
          print('exact physical',Z,flush=True)
       return Z
    S0=defaultdict(list)
    for i,W in enumerate(A0):
       a=next(w for w in W if w);S0[tuple(w/a for w in W)].append(i)
    pairs=[g for P in S0.values()for g in combinations(P,2)]
    for J in sorted(bestcells,key=lambda v:-len(v)):
       X=[ideas[i]for i in J];D=closure(C0,[Z[3]for Z in X],[Z[4]for Z in X]);assert D is not None
       F=[fmpq_mat([Z[1][g]for Z in X]).transpose()for g in range(n)];W=[]
       for i in range(n):
          a=fmpq_mat([[-z]for z in B0[i]]);y=sol(F[i],a)
          if y is not None:W.append(try_lambda(X,y,['B_zero',i]))
       for i,j in pairs:
          a=fmpq_mat([[-z]for z in B0[i]]);b=fmpq_mat([[-z]for z in B0[j]])
          y=solve_projective(F[i],F[j],a,b)
          if y is not None:W.append(try_lambda(X,y,['B_projective_in_same_A',i,j]))
       a=dict(parameter_dim=len(J),labels=[Z[0]for Z in X],Krylov_dim=D.ncols(),deletion_tests=W);Kg.append(a);print('family',len(J),D.ncols(),len(W),'elapsed',time.perf_counter()-start,flush=True)
       (p/f'F205-MULTIVARIATE-B-KRYLOV-{Path(path).stem}.json').write_text(json.dumps(dict(records=Kg,stats=ct,individual=[(j[0],j[-1])for j in ideas],best=best,scope='Each listed family is certified exact generically by joint M_i-invariant Krylov closure of im C0 annihilated by all defect maps E_i. Rational C(t) exact. Deletion search tries one exact affine witness per B-zero or paired-B proportionality pencil; not all parameters and not a global rank lower.'),indent=2)+chr(10))
    print(ct,'family count',len(Kg),'maxdim',max([len(J)for J in bestcells]+[0]),'minimum rank',best,time.perf_counter()-start,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else 65521,int(sys.argv[3])if len(sys.argv)>3 else 1)
