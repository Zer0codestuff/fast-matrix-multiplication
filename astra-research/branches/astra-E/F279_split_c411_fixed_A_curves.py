"""Look for exact independent fixed-first-factor deformations at a split c411 point."""
from collections import defaultdict, Counter
from itertools import product,combinations_with_replacement
from flint import fmpq,fmpq_mat,nmod_mat,fmpq_poly
from pathlib import Path
from array import array
from fractions import Fraction
import sys,time,json
from F258_stock_arithmetic_exact_beam import get
from F176_full_tensor_nine_columns_cross_group import unpack
from compose_E20_exact_rectangular import pack
from F193_nine_column_exact_tangent_lift import jac_columns
from F40_cross_group_rank_substitution import cols,rows,null
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod, pv, rows0, cols0, exact_poly_sparse
from F253_pair_split_coordinate_pade import per_coordinate
from F175_r45_independent_receiver_atlas import p

def prepare(lift,prime):
 J=json.load(open(lift));q,T=get(J['point']);Q,Z=pack(q,[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(a)if w}for a in U))for U in T]);T=unpack(Q,Z)
 d=[q[j]*q[(j+1)%3]for j in range(3)];A,B,C=d;n=len(T);N=len(J['tangent']);off=B+C;dd=A+off
 assert N==256
 K=fmpq_mat(n*dd,N)
 for j,L in enumerate(J['tangent']):
    for i,w in L:K[i,j]=fmpq(w)
 ig=[g*dd+j for g in range(n)for j in range(A)];F=[g*dd+j for g in range(n)for j in range(A,dd)];KA=rows(K,ig)
 VV=rows(K,F)*null(KA);assert VV.ncols()==173
 mod=lambda a:rational_mod(a,prime)
 R=[[[(i,mod(w))for i,w in enumerate(W.entries())if w]for W in U]for U in T]
 G=[]
 for i,j in product(range(q[2]),repeat=2):
    H={}
    for g,W in enumerate(R):
       for a,w in W[1]:
          if a%q[2]==i:H[g*off+(a//q[2])*q[2]+j]=w
       for a,w in W[2]:
          if a//q[0]==j:H[g*off+B+i*q[0]+a%q[0]]=-w
    G.append(H)
 P=defaultdict(list);Sc=[]
 for i,U in enumerate(T):
    L=U[0].entries();s=next(w for w in L if w);P[tuple(w/s for w in L)].append(i);Sc.append(s)
 for L in P.values():
    for i,j in product(L,repeat=2):
       k=mod(Sc[j]/Sc[i]);G.append({**{i*off+a:k*w%prime for a,w in R[j][1]},**{j*off+B+a:-w for a,w in R[i][2]}})
 L0=VV.transpose().tolist();O=sorted(range(len(L0)),key=lambda i:(sum(bool(w)for w in L0[i]),i));Z=[L0[i]for i in O]
 L=nmod_mat(n*off,len(G)+len(Z),[w for j in range(n*off)for w in [*[x.get(j,0)%prime for x in G],*[mod(v[j])for v in Z]]],prime)
 I=pv(L);g=sum(i<len(G)for i in I);ix=[i-len(G)for i in I if i>=len(G)];assert g==167 and len(ix)==6
 S=[Z[i]for i in ix];source=[O[i]for i in ix];res=defaultdict(int)
 for L in P.values():
    i=L[0]
    for j in L[1:]:
       a=T[i][0].entries();v=T[j][0].entries();k=next(k for k,w in enumerate(a)if w);s=Sc[j]/Sc[i]
       for h in range(A):
          u=[K[j*dd+h,r]-s*K[i*dd+h,r]-(a[h]/a[k])*(K[j*dd+k,r]-s*K[i*dd+k,r])for r in range(N)]
          if any(u):res[j,h]=u
 print('fixed A actual gauge rank',g,'complement',source,'nonzero counts',[sum(bool(w)for w in X)for X in S],'remaining pair tangent disparity rank',fmpq_mat(list(res.values())).rank()if res else 0,flush=True)
 return J,q,T,d,F,S,source,res

def run(lift,prime,N):
 tt=time.perf_counter();J,q,T,D,F,S,src,res=prepare(lift,prime);A,B,C=D;n=len(T);off=B+C;NN=n*off
 V,J0=jac_columns(q,T);J0=[J0[j]for j in F]
 f=p/f'F279-split-fixedA-rinv-{prime}.bin';fj=f.with_suffix('.json')
 if f.exists()and fj.exists():
    W=json.load(open(fj));u=W['cols'];r=W['rows'];AR=array('Q'if prime>2**32 else 'I')
    with f.open('rb') as h:AR.fromfile(h,len(u)**2)
    inv=nmod_mat(len(u),len(u),AR.tolist(),prime)
 else:
    L=nmod_mat(V,NN,prime)
    for j,R in enumerate(J0):
       for i,w in R:L[i,j]=rational_mod(w,prime)
    u=pv(L);M=cols0(L,u,prime);r=pv(M.transpose());assert len(u)==len(r)==NN-173
    inv=rows0(M,r,prime).inv();del L,M
    with f.open('wb')as h:
       for i in range(len(u)):array('Q'if prime>2**32 else 'I',[int(inv[i,j])for j in range(len(u))]).tofile(h)
    fj.write_text(json.dumps(dict(cols=u,rows=r,prime=prime,source=J['point']))+'\n')
 print('right inverse',len(u),time.perf_counter()-tt,flush=True)
 mod=lambda w:rational_mod(w,prime)
 JJ=[[(i,mod(x))for i,x in R if mod(x)]for R in J0]
 a0=[[(j,mod(w))for j,w in enumerate(U[0].entries())if w]for U in T]
 b0=[mod(w)for U in T for P in U[1:]for w in P.entries()]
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
 Q=[]
 for identifier,H in zip(src,S,strict=True):
    lmao=max((abs(x)for x in H if x),default=1)
    # Normalize with a rational primitive max to keep high-degree coefficients small.
    H=[x/lmao for x in H];s=[mod(w)for w in H];Seq=[b0,s];Ss=[mk(b0),mk(s)];bad=None
    for k in range(2,N+1):
       W=defaultdict(int)
       for i in range(1,k):
         for g,V in enumerate(a0):
           for (a,x),(b,y),(c,z)in product(V,Ss[i][g][0],Ss[k-i][g][1]):W[(a*B+b)*C+c]-=x*y*z
       R,ok=solve(W)
       if not ok:bad=k;break
       Seq.append(R);Ss.append(mk(R))
    rec=dict(tangent_id=identifier,formal_order=len(Seq)-1,first_failure=bad,normalized_scale=str(lmao))
    if not bad:
       R,stats=per_coordinate(Seq,prime,10,12);rec['reconstruction']=stats
       if R:
         D0,U=R;L=[U[g*off:g*off+B]for g in range(n)];M=[U[g*off+B:(g+1)*off]for g in range(n)]
         rec['exact']=exact_poly_sparse(T,L,M,q,D0)
         if rec['exact']:
            assert H==[U0[1]-D0[1]*U0[0]for U0 in U]
            rec.update(denominator=[str(w)for w in D0.coeffs()],numerators=[[[i,str(w)]for i,w in enumerate(V.coeffs())if w]for V in U])
    Q.append(rec);print({a:b for a,b in rec.items()if a not in ['denominator','numerators']},time.perf_counter()-tt,flush=True)
    (p/f'F279-SPLIT-FIXEDA-EXACT-RATIONAL-CURVES-{prime}.json').write_text(json.dumps(dict(source=J['point'],records=Q,scope='Splitting t=1 point. Fixed A individual actual rational directions only when polynomial coefficient proof succeeds; separate arcs are not a joint family.'),separators=(',',':'))+'\n')
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
