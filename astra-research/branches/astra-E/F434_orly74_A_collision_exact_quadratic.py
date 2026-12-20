"""Full exact normal map, including the obstruction rather than only modular nonzeros."""
from F366_orly74_full_exact_tangent import Chart,rows,cols,load_sparse,show
from F193_nine_column_exact_tangent_lift import rr
from F40_cross_group_rank_substitution import rows as QR
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod
from F353_orly74_nonlinear_arc_all_rational_endpoints import det
from flint import nmod_mat,fmpq,fmpq_mat,fmpq_poly
import hashlib,gzip,json,time,sys

def run(path):
 t0=time.perf_counter();J=json.load(open(path));K=json.load(open(J['exact_tangent']));pr=J['prime'];Q=Chart(J['source'],pr)
 I=K['pivot_derivative_rows'];C=K['pivot_derivative_cols'];W=rows(cols(Q.D,C),I).inv()
 U=[Q.Coeff(load_sparse(x,Q.d))for x in J['chart_basis']];D=[Q.QD(*a)for a in U];B=[-Q.QI*QR(H*Q.B,Q.I)for H in D];assert all(not any((Q.Pq*Z+H*Q.B).entries())for H,Z in zip(D,B,strict=True))
 rows0=[r*Q.b+j for r in range(len(Q.J))for j in range(Q.b)];norm=[];recovered=[];bad=[];nq=fmpq_mat(Q.ac,Q.b);extra={};primes=[2305843009213693921,2305843009213693907,2305843009213693723,2305843009213693693]
 for i,j in J['monomials']:
   H=D[i]*B[j]+Q.dyad(U[i][0],U[j][1])*Q.B
   if i!=j:H+=D[j]*B[i]+Q.dyad(U[j][0],U[i][1])*Q.B
   Z=W*rows(-Q.vec(Q.mod(H)),I)
   w=[fmpq(0)]*Q.d
   try:
      for c,v in zip(C,Z.entries(),strict=True):
         if v:w[c]=fmpq(str(rr(int(v),pr)))
   except ValueError:
      zz=list(map(int,Z.entries()));p0=pr
      for p2 in primes:
         if p2 not in extra:
            Q2=Chart(J['source'],p2);assert Q2.I==Q.I
            W2=rows(cols(Q2.D,C),I).inv();extra[p2]=Q2,W2
         Q2,W2=extra[p2];z2=(W2*rows(-Q2.vec(Q2.mod(H)),I)).entries();mi=pow(p0,-1,p2)
         zz=[v+p0*((int(u)-v)*mi%p2)for v,u in zip(zz,z2,strict=True)];p0*=p2
         try:
            cc=[fmpq(str(rr(v,p0)))for v in zz]
         except ValueError:continue
         for k,v in zip(C,cc,strict=True):w[k]=v
         print('CRT reconstruction',(i,j),'bits',p0.bit_length(),flush=True)
         break
      else:
         bad.append([i,j,'rational reconstruction after CRT']);continue
   R=H+Q.QD(*Q.Coeff(w))*Q.B;R-=Q.Pq*(Q.QI*QR(R,Q.I));u=QR(R,Q.J).entries()
   if any(u[k]for k in I):bad.append([i,j,'nonzero selected exact pivot']);continue
   if any(u):norm.append(((i,j),u))
   recovered.append(show(w))
 print('verified',len(recovered),'normal columns',len(norm),'failed',bad,time.perf_counter()-t0,flush=True)
 if bad:return
 ytags=sorted(set(j for (i,j),v in norm));assert set(i for (i,j),v in norm)=={0,1}; L=fmpq_mat([v for m,v in norm]);r=L.rank()
 A={m:v for m,v in norm};k=len(ytags)
 U0=fmpq_mat([[A[0,i][h]for i in ytags]for h in rows0]);U1=fmpq_mat([[A[1,i][h]for i in ytags]for h in rows0]);assert U0.ncols()==U1.ncols()
 from F40_cross_group_rank_substitution import ys
 good=None
 for t in (0,1,-1,2,-2,3):
    T=U0+t*U1;rank=T.rank()
    if good is None or rank>good[0]:good=(rank,t,T)
    if rank==k:break
 rank,t,T=good;Ii=ys(T);Ji=ys(fmpq_mat([[T[i,j]for j in Ii]for i in range(T.nrows())]).transpose());DD=det([[fmpq_poly([U0[i,j],U1[i,j]])for j in Ii]for i in Ji]);assert DD(t)
 spec=[[str(x),int((U0+x*U1).rank())]for x,e in DD.roots()];infty=int(U1.rank());print('exact quadratic rank',r,'columns',ytags,'pencil',rank,'pivots',Ii,Ji,'roots',spec,'infinity',infty,flush=True)
 out=dict(source=J['source'],quadratic=path,exact_monomials=len(recovered),quadratic_normal_rank=r,exact_rows=Q.h,monomials=[list(m)for m,v in norm],normal_exact_cols=[show(v)for m,v in norm],quadratic_corrections=recovered,pencil_coefficients=ytags,pencil_generic_rank=rank,pencil_rank_infty=infty,pencil_minor=[str(x)for x in DD.coeffs()],exact_exceptional_possible_ranks=spec,scope='Characteristic-zero normalized local quadratic obstruction and full rational rank pencil; no completeness claim about higher-order obstructions or all irrational roots.')
 with gzip.open('F434-ORLY74-A-COLLISION-EXACT-QUADRATIC.json.gz','wt')as g:json.dump(out,g,separators=(',',':'))
if __name__=='__main__':run(sys.argv[1])
