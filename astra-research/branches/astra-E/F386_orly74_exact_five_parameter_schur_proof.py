"""Checked exact A(x,y) and C(z1,z2,z3) simultaneous chart via cylindrical Schur identity."""
from itertools import product
from collections import Counter
from flint import fmpq,fmpq_mat,fmpq_mpoly_ctx
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys
from F384_orly74_pure_C_shift_transport_scout import purec
from F175_r45_independent_receiver_atlas import p
import time,sys,json
def mul(A,B,Z):
    assert A and B and len(A[0])==len(B)
    n=len(B[0]);I=[[(i,x)for i,x in enumerate(U)if x]for U in A]
    return [[sum((x*B[i][j]for i,x in U if B[i][j]),Z)for j in range(n)]for U in I]
def bareiss(M,R,ctx,ttl=None):
    """Polynomial solution M*N=det*R; deterministic min-degree/fill pivots."""
    n=len(M);m=len(R[0]);A=[u[:]+v[:]for u,v in zip(M,R,strict=True)]
    Z=ctx.constant(0);one=ctx.constant(1);prev=one;order=list(range(n));t0=time.perf_counter()
    for k in range(n-1):
       Rn=[sum(bool(A[i][j])for j in range(k,n))for i in range(k,n)]
       Cn=[sum(bool(A[i][j])for i in range(k,n))for j in range(k,n)]
       _,_,i,j=min((A[i][j].total_degree(),(Rn[i-k]-1)*(Cn[j-k]-1),i,j)for i,j in product(range(k,n),repeat=2)if A[i][j])
       if i!=k:A[i],A[k]=A[k],A[i]
       if j!=k:
          for U in A:U[j],U[k]=U[k],U[j]
          order[j],order[k]=order[k],order[j]
       w=A[k][k];V=A[k]
       if w==prev and not any(A[i][k]for i in range(k+1,n)):
          prev=w;continue
       for i in range(k+1,n):
           X=A[i];c=X[k]
           for j in range(k+1,n+m):
               if X[j] or c and V[j]:
                   x=w*X[j]-c*V[j]
                   if not x or prev==one:X[j]=x
                   else:
                      y,r=divmod(x,prev);assert not r,(k,i,j);X[j]=y
           X[k]=Z
       prev=w
       if ttl and k%3==0:print(ttl,'pivot',k,'degree',w.total_degree(),'terms',len(w.to_dict()),time.perf_counter()-t0,flush=True)
    D=A[n-1][n-1];assert D
    X=[[Z for j in range(m)]for i in range(n)]
    for i in range(n-1,-1,-1):
        for j in range(m):
            P=D*A[i][n+j]-sum((A[i][k]*X[k][j]for k in range(i+1,n)if A[i][k] and X[k][j]),Z)
            if P:
                Q,r=divmod(P,A[i][i]);assert not r,(i,j);X[i][j]=Q
    N=[None]*n
    for i,j in enumerate(order):N[j]=X[i]
    return N,D

def run(a_chart,c_arcs):
 t0=time.perf_counter();J=json.loads((p/a_chart).read_text());q,T=get(J['source']);A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);a,b,c=[len(U[0])for U in (A,B,C)]
 Zc=purec(c_arcs,C);S=[[g for g,V in enumerate(U)if any(V)]for U in Zc];assert len(set(sum(S,[])))==16
 M=fmpq_mpoly_ctx.get(('x','y'));Z=M.constant(0);one=M.constant(1)
 cv=lambda V:M.from_dict({(i,j):fmpq(w)for i,j,w in V})
 den=cv(J['denominator']);N=list(map(cv,J['numerators']));U=[];Da=[]
 for g in range(n):
    P=N[g*a:(g+1)*a];G=next(w for w in P if w)
    for v in P:
       if v:G=G.gcd(v)
       if G.total_degree()==0:break
    P=[w//G for w in P];d=den//G;assert all(w*G==u for w,u in zip(P,N[g*a:(g+1)*a],strict=True))
    assert d(0,0)
    # Normalize the constant term of d to one, so U(0,0)=stock A.
    d0=d(0,0);d/=d0;P=[w/d0 for w in P];Da.append(d);U.append(P)
    assert [w(0,0)for w in P]==A[g]
 changed=[g for g,V in enumerate(U)if any(w.total_degree()>0 for w in V)]
 print('nonconstant A columns',len(changed),'max primitive degree',max(w.total_degree()for V in U for w in V),flush=True)
 def dyad(H,K):return [[u[i]*v[j]for u,v in zip(H,K,strict=True)]for i,j in product(range(a),range(c))]
 P=dyad(U,C);Q=[dyad([U[g]for g in L],[H[g]for g in L])for H,L in zip(Zc,S,strict=True)]
 P0=fmpq_mat([[w(0,0)for w in V]for V in P]);I=ys(P0.transpose());P0I=rows(P0,I).inv()
 W0=[ [P0I[i,j]for j in range(n)]for i in range(n)]
 L=mul(W0,[P[i]for i in I],Z);LQ=[mul(W0,[R[i]for i in I],Z)for R in Q]
 W=[sum((R[i]for R in LQ),[])for i in range(n)]
 Cmat=[[L[i][j]for j in changed]for i in changed];Rhs=[W[i]for i in changed]
 T0,Delta=bareiss(Cmat,Rhs,M,'solve P')
 print('first symbolic solve degree',Delta.total_degree(),'terms',len(Delta.to_dict()),'seconds',time.perf_counter()-t0,flush=True)
 NX=[];im={g:i for i,g in enumerate(changed)}
 for i in range(n):
    if i in im:NX.append(T0[im[i]])
    else:NX.append([v*Delta-sum((L[i][g]*T0[j][k]for j,g in enumerate(changed)if L[i][g] and T0[j][k]),Z)for k,v in enumerate(W[i])])
 # Reduce common determinant singularities before composing residuals.
 G=Delta
 for R in NX:
    for w in R:
       if w:G=G.gcd(w)
       if G.total_degree()==0:break
    if G.total_degree()==0:break
 NX=[[w//G for w in V]for V in NX];Delta=Delta//G
 print('reduced W denominator',Delta.total_degree(),len(Delta.to_dict()),time.perf_counter()-t0,flush=True)
 assert mul([P[i]for i in I],NX,Z)==[[v*Delta for v in sum((R[i]for R in Q),[])]for i in I]
 print('verified all 74×16 polynomial solve rows',time.perf_counter()-t0,flush=True)
 PP=mul(P,NX,Z);offset=0
 E=[];Eker=[];ranks=[]
 for j,R in enumerate(Q):
    l=len(R[0]);T=[[q*Delta-v for q,v in zip(Q0,P0[offset:offset+l],strict=True)]for Q0,P0 in zip(R,PP,strict=True)]
    for i,X in enumerate(T):
       nonzero=[w for w in X if w]
       if not nonzero:continue
       G=nonzero[0]
       for w in nonzero[1:]:
          G=G.gcd(w)
          if G.total_degree()==0:break
       T[i]=[w//G for w in X]
    print('primitive residual',j,'max degree',max(w.total_degree()for X in T for w in X),time.perf_counter()-t0,flush=True)
    O=fmpq_mat([[w(0,0)for w in X]for X in T])
    I0=ys(O);J0=ys(cols(O,I0).transpose());r=len(I0);ranks.append(r)
    W0=[k for k in range(l)if k not in set(I0)]
    Piv=[[T[i][j]for j in I0]for i in J0];Rhs=[[-T[i][j]for j in W0]for i in J0]
    A0,d0=bareiss(Piv,Rhs,M)
    K0=[[Z for u in W0]for k in range(l)]
    for k,L in zip(I0,A0,strict=True):K0[k]=L
    for i,k in enumerate(W0):K0[k][i]=d0
    assert not any(w for t in mul(T,K0,Z)for w in t)
    # Exact center B coordinates in the U-polynomial gauge are B^orig / d_g.
    # Multiply each row denominator to prove E*B0=0 after clearing terms.
    K1=[[w for w in N[n*a+g*b:n*a+(g+1)*b]]for g in S[j]]
    Dd=one
    for g in S[j]:Dd=Dd*Da[g]//Dd.gcd(Da[g])
    K1=[[w*(Dd//Da[g])for w in X]for g,X in zip(S[j],K1,strict=True)]
    assert not any(w for t in mul(T,K1,Z)for w in t),('base incompatible',j)
    E.append(T);Eker.append(K0);offset+=l
 assert ranks==[1,1,3],ranks
 print('verified base and kernel ranks',ranks,time.perf_counter()-t0,flush=True)
 for j,L in enumerate(S):
    start=0
    for i,K in enumerate(S):
       W=[[NX[g][k]for k in range(start,start+len(K))]for g in L];start+=len(K)
       Y=mul(mul(E[j],W,Z),Eker[i],Z)
       assert not any(w for t in Y for w in t),('Krylov containment fails',j,i)
       print('exact invariant block',j,i,time.perf_counter()-t0,flush=True)
 def dump(w):return [[int(i),int(j),str(v)]for (i,j),v in sorted(w.to_dict().items())]
 out=dict(source=a_chart,pure_C_arcs=c_arcs,raw=J['source'],changed_A_cols=changed,known_pivots=I,C_shift_slots=S,C_shift_entries=[[[i,str(w)]for i,w in enumerate(U[g])if w]for U,K in zip(Zc,S,strict=True)for g in K],polynomial_A_denominators=[dump(w)for w in Da],
     denominator=dump(Delta),W_numerators=[[dump(w)for w in U]for U in NX],E_kernels=[[[dump(w)for w in U]for U in F]for F in Eker],normal_ranks=ranks,
     exact_base_replay=True,exact_inverse_replay=True,exact_nine_blocks=True,dimension=5,
     scope='Full rank-74 Q(x,y,z1,z2,z3) tensor identity with two A-only and three independent C-controls. Rational finite construction via checked Schur inverse; no rank drop or full smoothness asserted.')
 out['seconds']=time.perf_counter()-t0
 (p/'F386-ORLY74-EXACT-FIVE-PARAMETER-SCHUR-CHART-5-6.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
 print({k:v if k not in ('W_numerators','E_kernels','denominator','polynomial_A_denominators')else len(v)for k,v in out.items()},flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2])
