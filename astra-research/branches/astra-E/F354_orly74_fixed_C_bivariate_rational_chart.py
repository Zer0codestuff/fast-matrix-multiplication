"""Hensel lift in a fixed-C Orly74 chart, then exact coordinate-wise rational reconstruction."""
from collections import defaultdict,Counter
from itertools import product
from flint import nmod_mat,fmpq_poly,fmpq,fmpq_mpoly_ctx,nmod_poly
from F258_stock_arithmetic_exact_beam import get
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod,pv
from F193_nine_column_exact_tangent_lift import rr
from F175_r45_independent_receiver_atlas import p
import json,time,sys

def mpade(s,p,maxdeg):
    N=len(s)-1
    if not any(s):return (), (1,)
    for b in range(maxdeg+1):
       for a in range(maxdeg+1):
          if N-a<b+2:continue
          if b:
             M=nmod_mat([[s[k-j]for j in range(1,b+1)]+[(-s[k])%p]for k in range(max(a+1,b),N+1)],p)
             A,d=M.rref()
             idx=[next(j for j in range(b+1)if A[i,j])for i in range(d)]
             if b in idx or d<b:continue
             q=[1]+[int(A[j,b])for j in range(b)]
          else:q=[1]
          if any(sum(q[j]*s[k-j]for j in range(min(k,b)+1))%p for k in range(a+1,N+1)):continue
          pp=nmod_poly([sum(q[j]*s[k-j]for j in range(min(k,b)+1))%p for k in range(a+1)],p)
          qq=nmod_poly(q,p);g=pp.gcd(qq);pp//=g;qq//=g;a0=pow(int(qq[0]),-1,p)
          return tuple(int(k)*a0%p for k in pp.coeffs()),tuple(int(k)*a0%p for k in qq.coeffs())
    return None

def run(tangent,lines,quadratic,pr,depth,pair,scouts):
  t0=time.perf_counter();J=json.loads((p/tangent).read_text());K=json.loads((p/lines).read_text());L=json.loads((p/quadratic).read_text());assert L['exact_quadratic_lifts']==120
  q,T=get(J['stock']);A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);a,b,c=[len(U[0])for U in (A,B,C)];ab=a*c
  first=[next(i for i,w in enumerate(U)if w)for U in A];ids0=[(t,j,i)for t in range(n)for j,k in ((0,a),(1,b))for i in range(k)if j or i!=first[t]]
  idsA=[(t,i)for t,j,i in ids0 if j==0];ia=[i for i,(t,j,k)in enumerate(ids0)if j==0];d=len(idsA);dx=len(K['complement'])
  T0=[[rational_mod(w,pr)for w in V]for V in C];A0=[[rational_mod(w,pr)for w in V]for V in A]
  P=nmod_mat(ab,n,[(A0[g][i]*T0[g][j])%pr for i,j in product(range(a),range(c))for g in range(n)],pr)
  I=pv(P.transpose());assert len(I)==n;I0=sorted(set(range(ab))-set(I))
  def rows0(U,R):return nmod_mat(len(R),U.ncols(),[U[i,j]for i in R for j in range(U.ncols())],pr)
  PI=rows0(P,I).inv();P0=rows0(P,I0)
  V0=nmod_mat(n,b,[rational_mod(w,pr)for V in B for w in V],pr)
  G=nmod_mat(ab,d,pr)
  for e,(g,i) in enumerate(idsA):
     for j,w in enumerate(T0[g]):G[i*c+j,e]=w
  E=rows0(G,I0)-P0*(PI*rows0(G,I))
  Diff=nmod_mat(len(I0)*b,d,pr)
  for e,(g,i)in enumerate(idsA):
     for j in range(len(I0)):
        u=E[j,e]
        if u:
           for k in range(b):
              w=V0[g,k]
              if w:Diff[j*b+k,e]=u*w
  ir=L['chosen_rhs_pivots'];ic=L['chosen_linear_pivots']
  D0=nmod_mat(Diff.nrows(),len(ic),[Diff[i,j]for i in range(Diff.nrows())for j in ic],pr);W0=rows0(D0,ir).inv()
  def Evec(Q):
     X=rows0(Q,I0)-P0*(PI*rows0(Q,I))
     return nmod_mat(len(I0)*b,1,X.entries(),pr)
  def lift(x):
     W=nmod_mat(n,a,pr)
     for (i,j),w in zip(idsA,x,strict=True):
        if w:W[i,j]=w
     N=nmod_mat(ab,n,pr)
     for (g,i),w in zip(idsA,x,strict=True):
        if w:
           for j,z in enumerate(T0[g]):
              if z:N[i*c+j,g]=w*z%pr
     return N,W
  rr0={ix:{i:rational_mod(fmpq(w),pr)for i,w in J['exact_tangent'][ix]}for ix in pair}
  base=[x for U in A0 for x in U]+list(map(int,V0.entries()));All={}
  for z in range(11,11+scouts):
     v=[(rr0[pair[0]].get(i,0)+z*rr0[pair[1]].get(i,0))%pr for i in ia]
     P1,U1=lift(v);B1=-PI*rows0(P1*V0,I);assert P*B1+P1*V0==nmod_mat(ab,b,pr)
     NS=[P,P1];BS=[V0,B1];S=[base,list(map(int,U1.entries()))+list(map(int,B1.entries()))]
     for k in range(2,depth+1):
        RHS=-sum((NS[j]*BS[k-j]for j in range(1,k)),nmod_mat(ab,b,pr))
        rhs=Evec(RHS);x=W0*rows0(rhs,ir)
        if D0*x!=rhs:break
        Y=[0]*d
        for j,w in zip(ic,x.entries(),strict=True):Y[j]=int(w)
        Nk,Uk=lift(Y);Bk=PI*rows0(RHS-Nk*V0,I)
        assert P*Bk+Nk*V0==RHS;NS.append(Nk);BS.append(Bk);S.append(list(map(int,Uk.entries()))+list(map(int,Bk.entries())))
     if len(S)!=depth+1:print('bad formal order',z,len(S)-1,flush=True);continue
     Y=[];Cache={};bad=0;maxd=min(15,(depth-3)//2)
     for U in zip(*S,strict=True):
        if U not in Cache:Cache[U]=mpade(U,pr,maxd)
        Y.append(Cache[U])
        if Y[-1]is None:bad+=1
     All[z]=Y;print('slope',z,'distinct',len(Cache),'failed',bad, time.perf_counter()-t0,flush=True)
  Ctx=fmpq_mpoly_ctx.get(('x','y'));Memo={};R=[];fail=[];norms=Counter()
  Invs={}
  def irow(V):
     Z=tuple(V);n=len(V)
     if Z not in Invs:Invs[Z]=nmod_mat([[pow(z,e,pr)for e in range(n)]for z in Z],pr).inv()
     return Invs[Z]
  def poly(H,j):
     Z={}
     for k in range(j+1):
       u=k+1
       M=[(z,L[k])for z,L in H[:u]]
       if len(M)<u:return None
       V=irow([z for z,w in M])*nmod_mat([[w]for z,w in M],pr)
       for e,w in enumerate(V.entries()):
           if w:
              try:Z[k-e,e]=fmpq(str(rr(int(w),pr)))
              except ValueError:return None
     return Ctx.from_dict(Z)
  for i in range(len(base)):
     h=tuple(V[i]for V in All.values())
     if h not in Memo:
        data={z:V[i]for z,V in All.items()if V[i] is not None}
        F=Counter((len(a),len(b))for a,b in data.values())
        if not F:Memo[h]=None
        else:
          a0,b0=max(F,key=lambda k:(F[k],sum(k),k));G=[(z,(a,b))for z,(a,b)in sorted(data.items())if (len(a),len(b))==(a0,b0)]
          p0=Ctx.constant(0)if not a0 else poly([(z,a)for z,(a,b)in G],a0-1)
          q0=poly([(z,b)for z,(a,b)in G],b0-1)
          if p0 is not None and q0 is not None:assert q0;Memo[h]=(p0,q0)
          else:Memo[h]=None
     W=Memo[h]
     if W is None:fail.append(i)
     R.append(W)
  O=dict(source=J['stock'],pair=pair,modulus=pr,formal_order=depth,scout_slopes=list(All),unique_coordinate_tracks=len(Memo),fail=fail,seconds=time.perf_counter()-t0)
  if not fail:
     den=Ctx.constant(1)
     for q0 in set(str(q0)for p0,q0 in R):
        # Deduplicate without assuming mpoly objects are hashable.
        V=next(v for w,v in R if str(v)==q0)
        den=den*V//den.gcd(V)
     H=den.to_dict();den=den/H[(0,0)]
     V=[n*(den//d)for n,d in R]
     A1=[[(i,w)for i,w in enumerate(V[j*a:(j+1)*a])if w]for j in range(n)]
     B1=[[(i,w)for i,w in enumerate(V[n*a+j*b:n*a+(j+1)*b])if w]for j in range(n)]
     C1=[[(i,w)for i,w in enumerate(U)if w]for U in C];Z={}
     for Wa,Wb,Wc in zip(A1,B1,C1,strict=True):
        for (i,u),(j,v),(k,w) in product(Wa,Wb,Wc):
           t=(i,j,k);Z[t]=Z.get(t,Ctx.constant(0))+u*v*fmpq(str(w))
     rhs={(i*q[1]+j,j*q[2]+k,k*q[0]+i):den*den for i,j,k in product(*map(range,q))}
     O['exact']={i:w for i,w in Z.items()if w}==rhs
     if O['exact']:
        def dump(x):return [[int(i),int(j),str(w)]for (i,j),w in sorted(x.to_dict().items())]
        O.update(denominator=dump(den),numerators=[dump(x)for x in V])
  (p/f'F354-ORLY74-BIVARIATE-RATIONAL-CHART-{pair[0]}-{pair[1]}-k{depth}.json').write_text(json.dumps(O,separators=(',',':'))+'\n')
  print({k:v if k not in ('numerators','fail')else len(v)for k,v in O.items()},flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2],sys.argv[3],int(sys.argv[4]),int(sys.argv[5]),list(map(int,sys.argv[6].split(','))),int(sys.argv[7]))
