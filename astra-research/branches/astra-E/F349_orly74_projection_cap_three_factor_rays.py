"""Exact modular span dimension proof for each triple of original C rays."""
from collections import Counter
from itertools import product,combinations
from flint import fmpq,fmpq_mat,nmod_mat
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys,null
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod,pv
from F175_r45_independent_receiver_atlas import p
import json,time,sys
def run(fn,fixed,k):
    t0=time.perf_counter();q,T=get(fn);r=len(T);a0,b0=[i for i in range(3)if i!=fixed];A,B,C=[[U[j]for U in T]for j in (a0,b0,fixed)];a,b,c=[len(U[0])for U in (A,B,C)]
    N=fmpq_mat([[A[g][i]*C[g][j]for g in range(r)]for i,j in product(range(a),range(c))]);I=ys(N.transpose());I1=[i for i in range(a*c)if i not in set(I)]
    P=rows(N,I).inv();D=rows(N,I1)*P;pr=65521;Z=[];n=len(I1)
    for V in C:
       Q=fmpq_mat(a*c,a)
       for i,j in product(range(a),range(c)):Q[i*c+j,i]=V[j]
       E=rows(Q,I1)-D*rows(Q,I);Y=nmod_mat(n,a,[rational_mod(w,pr)for w in E.entries()],pr)
       R=pv(Y);assert len(R)==a-1
       Z.append([[int(Y[i,j])for j in R]for i in range(n)])
    A1=[[rational_mod(w,pr)for w in U]for U in A];C1=[[rational_mod(w,pr)for w in U]for U in C]
    C2=Counter();miss=[]
    for i,S in enumerate(combinations(range(r),k)):
       if nmod_mat([C1[j]for j in S],pr).rank()!=k:
           C2['C dependencies']+=1;miss.append((S,-1));continue
       if nmod_mat([A1[j]for j in S],pr).rank()!=k:
           C2['A dependencies']+=1
       M=nmod_mat(n,k*(a-1),[v for i in range(n)for j in S for v in Z[j][i]],pr);s=M.rank()
       if s==k*(a-1):C2['full projection cap']+=1;continue
       C2['defective cap']+=1;miss.append((S,k*a-s))
    H=dict(records=miss,stock=fn,fixed=fixed,k=k,counts=C2,seconds=time.perf_counter()-t0,
      scope='For pairwise nonproportional A factors (known from exact F347 source comparisons or explicit modular projective census), independent original C rays and maximal mod-p lifted image rank certify the exact cap consists only of their original dyads, so no additional rank-one point in that C-ray subspace. Defective caps remain to be checked.')
    (p/f'F349-ORLY74-DYAD-SPAN-CAP-{k}-RAYS-LEG{fixed}.json').write_text(json.dumps(H,separators=(',',':'))+'\n');print({k:v if k!='records'else len(v)for k,v in H.items()},flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
