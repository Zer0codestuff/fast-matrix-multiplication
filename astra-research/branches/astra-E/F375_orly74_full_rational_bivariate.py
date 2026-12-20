"""Simultaneous cross-fixed mixed A/C chart by exact bivariate reconstruction."""
from collections import Counter,defaultdict
from itertools import product
from flint import nmod_mat,fmpq_mpoly_ctx,fmpq
from F366_orly74_full_exact_tangent import Chart,rows,cols,load_sparse
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod
from F193_nine_column_exact_tangent_lift import rr
from F354_orly74_fixed_C_bivariate_rational_chart import mpade
from F175_r45_independent_receiver_atlas import p
import time,sys,json
def run(path,dep,pair,scouts):
 t0=time.perf_counter();J=json.loads((p/path).read_text());K=json.loads((p/J['exact_tangent']).read_text());pr=J['prime']
 Q=Chart(J['source'],pr);n,a,b,c=Q.n,Q.a,Q.b,Q.c
 I=K['pivot_derivative_rows'];ic=K['pivot_derivative_cols']
 D=cols(Q.D,ic);Wi=rows(D,I).inv();D0=nmod_mat(Q.ac,b,pr)
 f=lambda w:rational_mod(w,pr)
 basis=[[f(w)for w in load_sparse(J['chart_basis'][i],Q.d)]for i in pair]
 def coe(U,V,W):return list(map(int,U.entries()))+list(map(int,V.entries()))+list(map(int,W.entries()))
 def arc(z):
    U,V=Q.Coeff([(u+z*v)%pr for u,v in zip(*basis,strict=True)]);M=Q.MD(U,V)
    B=-Q.PI*rows(M*Q.Bm,Q.I);assert Q.P*B+M*Q.Bm==D0
    AS,CS,BS,MS=[Q.Am,U],[Q.Cm,V],[Q.Bm,B],[Q.P,M]
    S=[coe(Q.Am,Q.Bm,Q.Cm),coe(U,B,V)]
    for k in range(2,dep+1):
       M2=sum((Q.dyad(AS[j],CS[k-j])for j in range(1,k)),nmod_mat(Q.ac,n,pr))
       T=-M2*Q.Bm-sum((MS[j]*BS[k-j]for j in range(1,k)),D0)
       r=Q.vec(T);z=Wi*rows(r,I)
       if D*z!=r:break
       hx=[0]*Q.d
       for i,w in zip(ic,z.entries(),strict=True):hx[i]=int(w)
       U,V=Q.Coeff(hx);M=Q.MD(U,V)
       B=Q.PI*rows(T-M*Q.Bm,Q.I)
       assert Q.P*B+M*Q.Bm==T
       AS.append(U);CS.append(V);BS.append(B);MS.append(M+M2);S.append(coe(U,B,V))
    return S
 All={};spec=p/f'F375-ORLY74-MIXED-ARC-FORMAL-TRACKS-{pair[0]}-{pair[1]}-k{dep}.json'
 if spec.exists():
    All={int(k):[None if w is None else tuple(tuple(x)for x in w)for w in V]for k,V in json.loads(spec.read_text()).items()}
 for slope in range(11,11+scouts):
    if slope in All:continue
    V=arc(slope);Far={};L=[]
    if len(V)!=dep+1:
      print('higher obstruction',slope,len(V)-1,flush=True);continue
    for U in zip(*V,strict=True):
       if U not in Far:Far[U]=mpade(U,pr,min(17,(dep-3)//2))
       L.append(Far[U])
    All[slope]=L
    spec.write_text(json.dumps(All,separators=(',',':'))+'\n')
    print('slope',slope,'distinct tracks',len(Far),'failed',sum(u is None for u in L),'seconds',time.perf_counter()-t0,flush=True)
 if not All:return
 Ctx=fmpq_mpoly_ctx.get(('x','y'))
 Invs={}
 def poly(H,j):
    Z={}
    for k in range(j+1):
       data=H[:k+1]
       if len(data)<k+1:return None
       U=tuple(z for z,L in data);D=Invs.get(U)
       if D is None:Invs[U]=D=nmod_mat([[pow(z,e,pr)for e in range(k+1)]for z in U],pr).inv()
       V=D*nmod_mat([[L[k]]for z,L in data],pr)
       for e,w in enumerate(V.entries()):
           if w:
              try:Z[k-e,e]=fmpq(str(rr(int(w),pr)))
              except ValueError:return None
    return Ctx.from_dict(Z)
 pts=sorted(All);Memo={};R=[];fail=[]
 for i in range(len(All[pts[0]])):
    v=tuple(All[z][i]for z in pts)
    if v not in Memo:
      data={z:w for z,w in zip(pts,v,strict=True)if w is not None};ans=None
      F=Counter((len(a),len(b))for a,b in data.values())
      if F:
        (a0,b0),_=max(F.items(),key=lambda kv:(kv[1],sum(kv[0]),kv[0]))
        S=[(z,(u,v))for z,(u,v)in data.items()if (len(u),len(v))==(a0,b0)]
        X=Ctx.constant(0)if not a0 else poly([(z,a)for z,(a,b)in S],a0-1)
        Y=poly([(z,b)for z,(a,b)in S],b0-1)
        if X is not None and Y is not None and Y:ans=(X,Y)
      Memo[v]=ans
    if Memo[v] is None:fail.append(i)
    R.append(Memo[v])
 O=dict(source=J['source'],input=path,pair=pair,modulus=pr,formal_order=dep,scout_slopes=pts,unique_coordinate_tracks=len(Memo),fail=fail)
 if not fail:
    den=Ctx.constant(1);Do={str(Y):Y for X,Y in R}
    for V in Do.values():den=den*V//den.gcd(V)
    den=den/den.to_dict()[0,0]
    V=[X*(den//Y)for X,Y in R]
    print('verified reconstruction pending replay',den.total_degree(),'sparse terms',len(den.to_dict()),time.perf_counter()-t0,flush=True)
    A1=[[(i,w)for i,w in enumerate(V[g*a:(g+1)*a])if w]for g in range(n)]
    B1=[[(i,w)for i,w in enumerate(V[n*a+g*b:n*a+(g+1)*b])if w]for g in range(n)]
    C1=[[(i,w)for i,w in enumerate(V[n*(a+b)+g*c:n*(a+b)+(g+1)*c])if w]for g in range(n)]
    Z=defaultdict(lambda:Ctx.constant(0))
    for L0,L1,L2 in zip(A1,B1,C1,strict=True):
      for (i,u),(j,v),(k,w)in product(L0,L1,L2):Z[i,j,k]+=u*v*w
    q=Q.q;goal={(i*q[1]+j,j*q[2]+k,k*q[0]+i):den**3 for i,j,k in product(*map(range,q))}
    O['exact']={i:w for i,w in Z.items()if w}==goal
    if O['exact']:
      def dump(F):return [[int(i),int(j),str(w)]for (i,j),w in sorted(F.to_dict().items())]
      O.update(denominator=dump(den),numerators=list(map(dump,V)),replayed_coeff_rows=len(Z),full_A_B_C=True)
 O['seconds']=time.perf_counter()-t0
 (p/f'F375-ORLY74-MIXED-RATIONAL-CHART-{pair[0]}-{pair[1]}-k{dep}.json').write_text(json.dumps(O,separators=(',',':'))+'\n')
 print({k:v if k not in ('numerators','fail')else len(v)for k,v in O.items()},flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),list(map(int,sys.argv[3].split(','))),int(sys.argv[4]))
