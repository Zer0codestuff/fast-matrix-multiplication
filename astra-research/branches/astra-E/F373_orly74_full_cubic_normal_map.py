"""Third-order normal form after exactly verified quadratic lifts; full Orly74 chart."""
from collections import Counter
from itertools import combinations_with_replacement
from flint import nmod_mat
from F366_orly74_full_exact_tangent import Chart,rows,cols,load_sparse
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod,pv
from F175_r45_independent_receiver_atlas import p
import time,sys,json
def run(path,pr):
 tick=time.perf_counter();J=json.loads((p/path).read_text());K=json.loads((p/J['exact_tangent']).read_text());Q=Chart(J['source'],pr)
 assert J['exact_all_quadratics_lifted']==len(J['monomials']);d=len(J['chart_basis'])
 f=lambda w:rational_mod(w,pr)
 def pull(L):return Q.Coeff([f(w)for w in load_sparse(L,Q.d)])
 AB=[pull(x)for x in J['chart_basis']]
 M0=[Q.MD(U,V)for U,V in AB]
 B0=[-Q.PI*rows(H*Q.Bm,Q.I)for H in M0]
 assert all(not any((Q.P*B+M*Q.Bm).entries())for B,M in zip(B0,M0,strict=True))
 AB2={};M2={};B2={}
 for (i,j),L in zip(J['monomials'],J['quadratic_corrections'],strict=True):
   U,V=AB[i];W,X=AB[j];L1,L2=AB2[i,j]=pull(L)
   E=Q.MD(L1,L2)+Q.dyad(U,X)
   if i!=j:E+=Q.dyad(W,V)
   M2[i,j]=E
   H=E*Q.Bm+M0[i]*B0[j]
   if i!=j:H+=M0[j]*B0[i]
   B=-Q.PI*rows(H,Q.I)
   assert not any((Q.P*B+H).entries())
   B2[i,j]=B
 I=K['pivot_derivative_rows'];ic=K['pivot_derivative_cols']
 D=cols(Q.D,ic);Wi=rows(D,I).inv()
 mon=list(combinations_with_replacement(range(d),3));stats=Counter();bad=[];normals=[]
 for start in range(0,len(mon),50):
   R=[]
   for S in mon[start:start+50]:
      H=nmod_mat(Q.ac,Q.b,pr)
      for u in set(S):
          z=list(S);z.remove(u);z=tuple(z)
          U,V=AB[u];X,Y=AB2[z]
          H+=M0[u]*B2[z]+M2[z]*B0[u]+(Q.dyad(U,Y)+Q.dyad(X,V))*Q.Bm
      R.append(Q.vec(H).entries())
   E=nmod_mat(R,pr).transpose();P=D*(Wi*rows(E,I));T=E-P
   for S,Y in zip(mon[start:start+50],T.transpose().tolist(),strict=True):
      if any(Y):
          bad.append([S,[(i,int(w))for i,w in enumerate(Y)if w]])
      stats[str(tuple(sorted(Counter(S).values())))]+=1
   print('finished',min(start+50,len(mon)),'nonzero cubic normals',len(bad),'seconds',time.perf_counter()-tick,flush=True)
 O=dict(source=J['source'],quadratic=path,prime=pr,verified_modular_cubics=len(mon),monomial_counts=stats,nonzero_cubic_normals=bad,
    scope='Full Hensel cubic residual after exact quadratic lifts in pivot slice, verified modulo this prime; unless a nonzero residual is found, this is not by itself a characteristic-zero cubic proof.')
 (p/f'F373-ORLY74-FULL-CUBIC-NORMAL-MAP-p{pr}.json').write_text(json.dumps(O,separators=(',',':'))+'\n')
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))
