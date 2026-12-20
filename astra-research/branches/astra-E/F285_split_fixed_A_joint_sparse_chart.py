"""Actual simultaneous six-parameter fixed-A deformation at the split c411 point, if exact replay passes."""
from collections import defaultdict, Counter
from itertools import product
from flint import nmod_mat,fmpq_poly
from array import array
import os,json,time,sys
import F264_full_grouped_chart_active_coordinate_interpolation as I
from F279_split_c411_fixed_A_curves import prepare
from F193_nine_column_exact_tangent_lift import jac_columns
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod,exact_poly_sparse
from F253_pair_split_coordinate_pade import per_coordinate
from F175_r45_independent_receiver_atlas import p

def series(lift,N,paths):
 tt=time.perf_counter();prime=int(os.environ['F264_PRIME']);J,q,T,D,F,S,src,res=prepare(lift,prime);A,B,C=D;n=len(T);off=B+C;NN=n*off
 # Use exactly the six normalized generators whose individually simple factors were replayed.
 R0=json.load(open(p/f'F279-SPLIT-FIXEDA-EXACT-RATIONAL-CURVES-{prime}.json'))
 from flint import fmpq
 S=[[w/fmpq(R['normalized_scale'])for w in U]for U,R in zip(S,R0['records'],strict=True)]
 V,J0=jac_columns(q,T);J0=[J0[j]for j in F]
 f=p/f'F279-split-fixedA-rinv-{prime}.bin';fj=f.with_suffix('.json')
 W=json.load(open(fj));u=W['cols'];r=W['rows'];AR=array('Q'if prime>2**32 else 'I')
 with f.open('rb') as h:AR.fromfile(h,len(u)**2)
 inv=nmod_mat(len(u),len(u),AR.tolist(),prime);del AR
 mod=lambda w:rational_mod(w,prime);JJ=[[(i,mod(w))for i,w in R if mod(w)]for R in J0]
 a0=[[(j,mod(w))for j,w in enumerate(U[0].entries())if w]for U in T];bb=[w for U in T for P in U[1:]for w in P.entries()];b0=list(map(mod,bb))
 def mk(U):
    z=lambda u:[(i,x)for i,x in enumerate(u)if x]
    return [(z(U[g*off:g*off+B]),z(U[g*off+B:(g+1)*off])) for g in range(n)]
 def solve(W):
    a=inv*nmod_mat(len(r),1,[W.get(i,0)%prime for i in r],prime);R=[0]*NN;Z=defaultdict(int,W)
    for i,h in enumerate(u):
       w=int(a[i,0]);R[h]=w
       if w:
          for k,v in JJ[h]:Z[k]-=w*v
    return R,not any(w%prime for w in Z.values())
 Sc=[];P=defaultdict(list)
 for i,U in enumerate(T):
    L=U[0].entries();s=next(w for w in L if w);Y=tuple(w/s for w in L);P[Y].append(i);Sc.append(s)
 groups=list(P.values());ig={i:g for g,L in enumerate(groups)for i in L};sz=A*len(groups)
 AA=[w for L in P for w in L];AA0=list(map(mod,AA));base=AA+bb
 J=dict(J,source=J['point']); meta=(J,q,T,D,groups,ig,Sc,base,S,V,J0,sz)
 for a in paths:
    c=a[:6];b=[sum(mod(U[j])*k for U,k in zip(S,c,strict=True))%prime for j in range(NN)];Seq=[b0,b];Ss=[mk(b0),mk(b)];bad=None
    for k in range(2,N+1):
       W=defaultdict(int)
       for i in range(1,k):
         for g,V in enumerate(a0):
           for (a0j,x),(b0j,y),(c0j,z)in product(V,Ss[i][g][0],Ss[k-i][g][1]):W[(a0j*B+b0j)*C+c0j]-=x*y*z
       R,ok=solve(W)
       if not ok:bad=k;break
       Seq.append(R);Ss.append(mk(R))
    yield a,[AA0+Seq[0]]+[[0]*sz+Y for Y in Seq[1:]],bad,meta

def diag(lift,n):
 tt=time.perf_counter();R=[]
 E=[[1]*6+[0]*4,[1,2,-1,-1,2,1]+[0]*4,[2,-1,3,1,-1,2]+[0]*4]
 for a,S,bad,meta in series(lift,n,E):
    J,q,T,D,G,ig,Sc,base,H,V,JC,size=meta;A,B,C=D;off=B+C
    Q=dict(slopes=a,first_failure=bad,order=len(S)-1)
    if not bad:
       U,stats=per_coordinate(S,int(os.environ['F264_PRIME']),10,10);Q['reconstruction']=stats
       if U:
          E0,Z=U;P=Z[size:];K=[P[g*off:g*off+B]for g in range(len(T))];M=[P[g*off+B:(g+1)*off]for g in range(len(T))]
          Q['exact']=exact_poly_sparse(T,K,M,q,E0)
          if Q['exact']:Q.update(denominator_factors=[[str(f),int(m)]for f,m in E0.factor()[1]],denominator=[str(w)for w in E0.coeffs()],numerators=[[[i,str(w)]for i,w in enumerate(P.coeffs())if w]for P in Z])
    R.append(Q);print({a:b for a,b in Q.items()if a not in ['denominator','numerators']},time.perf_counter()-tt,flush=True)
    (p/'F285-SPLIT-FIXED-A-SIX-DIAGONALS.json').write_text(json.dumps(dict(records=R,source=J['source']),separators=(',',':'))+'\n')
if __name__=='__main__':
 os.environ['F264_PRIME']='2305843009213693951'
 os.environ['F264_TAG']='F285-SPLIT-FIXED-A-EXACT-'
 if sys.argv[2]=='d':diag(sys.argv[1],int(sys.argv[3]))
 else:
    I.series=series;I.run(sys.argv[1],list(range(6)),int(sys.argv[2]),int(sys.argv[3]))
