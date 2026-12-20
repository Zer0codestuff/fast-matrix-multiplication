"""Full Orly74 quadratic normal map and pure/mixed fixed-leg controls."""
from F366_orly74_full_exact_tangent import Chart,rows,cols,load_sparse,show
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod,pv
from F193_nine_column_exact_tangent_lift import rr
from F175_r45_independent_receiver_atlas import p
from itertools import combinations_with_replacement
from flint import nmod_mat,fmpq_mat,fmpq
import sys,time,json
def nul(M):return not any(M.entries())
def run(full,pr):
 t0=time.perf_counter();J=json.loads((p/full).read_text());Q=Chart(J['source'],pr);d=Q.d
 f=lambda w:rational_mod(fmpq(w),pr)
 C=J.get('fixed_extra',[]);assert len(C)==2
 raw=[load_sparse(x,d)for S in C for x in S['tangents']]
 lm=[len(S['tangents'])for S in C]
 g=Q.physical_gl();allx=g+raw
 M=nmod_mat([[f(w)for w in x]for x in allx],pr).transpose();ic=pv(M);gd=sum(i<len(g)for i in ic);assert gd==J['physical_gauge_dim']
 joint=[i-len(g)for i in ic if i>=len(g)]
 print('pure charts',lm,'joint rank modulo gauges',len(joint),'full quotient',J['exact_full_tangent_dim']-gd,'joint',joint,flush=True)
 x=[raw[i]for i in joint];tag=[('fixed_C' if i<lm[0]else 'fixed_A',i if i<lm[0]else i-lm[0])for i in joint]
 if len(ic)!=J['exact_full_tangent_dim']:
   addition=[load_sparse(J['tangent'][i],d)for i in J['gauge_extra_tangent_ids']]
   M=nmod_mat([[f(w)for w in x]for x in [*allx,*addition]],pr).transpose();jc=pv(M)
   x+=[addition[i-len(allx)]for i in jc if i>=len(allx)]
   tag +=[('neither_fixed',i-len(allx))for i in jc if i>=len(allx)]
   assert len(jc)==J['exact_full_tangent_dim']
 v=[Q.Coeff([f(w)for w in u])for u in x]
 M=[Q.MD(U,V)for U,V in v]
 B=[-Q.PI*rows(H*Q.Bm,Q.I)for H in M]
 assert all(nul(Q.P*Z+H*Q.Bm)for Z,H in zip(B,M,strict=True))
 I=J['pivot_derivative_rows'];K=J['pivot_derivative_cols']
 D=cols(Q.D,K);W=rows(D,I).inv()
 Z=[];mon=list(combinations_with_replacement(range(len(x)),2))
 for i,j in mon:
   U,V=v[i];W0,X=v[j]
   T=M[i]*B[j]+Q.dyad(U,X)*Q.Bm
   if i!=j:T+=M[j]*B[i]+Q.dyad(W0,V)*Q.Bm
   Z.append(Q.vec(T).entries())
 RHS=nmod_mat(Z,pr).transpose()
 U=W*rows(RHS,I);N=RHS-D*U
 nr=N.rank();ip=pv(N.transpose());Nm=rows(N,ip);assert len(ip)==nr
 print('quadratic normal map rank',nr,'columns',len(mon),'nonzero normal monomials',[m for m,w in zip(mon,N.transpose().tolist(),strict=True)if any(w)],time.perf_counter()-t0,flush=True)
 F=dict(source=J['source'],exact_tangent=full,chart_basis=[show(u)for u in x],tags=tag,pure_extras=lm,joint_modular_dimension=len(joint),prime=pr,quadratic_normal_rank_lower=nr,normal_modular_basis=[[i,str(int(w))]for i,w in enumerate(Nm.entries())if w],normal_modular_row_indices=ip,monomials=mon)
 dest=p/f'F367-ORLY74-FULL-NORMALIZED-QUADRATIC-MAP-p{pr}.json'
 dest.write_text(json.dumps(F,separators=(',',':'))+'\n')
 if nr==0 and pr>10**12:
    # Rationally lift every modular correction and check full exact tensor rows.
    qv=[Q.Coeff(u)for u in x];qM=[Q.QD(U,V)for U,V in qv]
    from F40_cross_group_rank_substitution import rows as qrows
    qB=[-Q.QI*qrows(H*Q.B,Q.I)for H in qM]
    correction=[]
    for z,(i,j) in enumerate(mon):
       X,V=qv[i];Y,W0=qv[j]
       T=qM[i]*qB[j]+Q.dyad(X,W0)*Q.B
       if i!=j:T+=qM[j]*qB[i]+Q.dyad(Y,V)*Q.B
       w=[fmpq(0)]*d
       for k,h in zip(K,U.transpose().tolist()[z],strict=True):
          if h:w[k]=fmpq(str(-rr(int(h),pr)))
       A0,C0=Q.Coeff(w);T+=Q.QD(A0,C0)*Q.B
       Z0=-Q.QI*qrows(T,Q.I);assert Q.Pq*Z0+T==fmpq_mat(Q.ac,Q.b),(i,j)
       correction.append(show(w))
    F['exact_all_quadratics_lifted']=len(correction);F['quadratic_corrections']=correction
    F['exact_replay_coefficient_count']=len(correction)*Q.ac*Q.b
 F.update(seconds=time.perf_counter()-t0,scope='Full local quadratic normal map, center Orly rank74, normalize first nonzero A and C coordinates and eliminate B exactly; ambient structural obstructions not global rank lower bounds.')
 dest.write_text(json.dumps(F,separators=(',',':'))+'\n');print({k:v for k,v in F.items()if k not in ('chart_basis','quadratic_corrections','normal_modular_basis','monomials')},flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))
