"""Third-order normal form after exactly verified quadratic lifts; full Orly74 chart."""
from collections import Counter
from itertools import combinations_with_replacement
from flint import nmod_mat,fmpq,fmpq_mat
from F366_orly74_full_exact_tangent import Chart,rows,cols,load_sparse,show
from F193_nine_column_exact_tangent_lift import rr
from F40_cross_group_rank_substitution import rows as qrows
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod,pv
from F175_r45_independent_receiver_atlas import p
import time,sys,json,gzip,hashlib
def run(path,pr):
 tick=time.perf_counter();J=json.loads((p/path).read_text());K=json.loads((p/J['exact_tangent']).read_text());Q=Chart(J['source'],pr)
 assert J['exact_all_quadratics_lifted']==len(J['monomials']);d=len(J['chart_basis'])
 f=lambda w:rational_mod(w,pr)
 def pull(L):return Q.Coeff([f(w)for w in load_sparse(L,Q.d)])
 def exact(L):return Q.Coeff(load_sparse(L,Q.d))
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
 exact1=[exact(x)for x in J['chart_basis']]
 exM0=[Q.QD(U,V)for U,V in exact1]
 exB0=[-Q.QI*qrows(H*Q.B,Q.I)for H in exM0]
 assert all(Q.Pq*B+M*Q.B==fmpq_mat(Q.ac,Q.b)for B,M in zip(exB0,exM0,strict=True))
 exact2={};exM2={};exB2={}
 for (i,j),L in zip(J['monomials'],J['quadratic_corrections'],strict=True):
   U,V=exact1[i];W,X=exact1[j];L1,L2=exact2[i,j]=exact(L)
   E=Q.QD(L1,L2)+Q.dyad(U,X)
   if i!=j:E+=Q.dyad(W,V)
   exM2[i,j]=E
   H=E*Q.B+exM0[i]*exB0[j]
   if i!=j:H+=exM0[j]*exB0[i]
   B=-Q.QI*qrows(H,Q.I)
   assert Q.Pq*B+H==fmpq_mat(Q.ac,Q.b)
   exB2[i,j]=B
 dump=gzip.open(p/f'F380-ORLY74-FULL-CUBIC-EXACT-CORRECTIONS-p{pr}.jsonl.gz','wt')
 good=0;z0=fmpq_mat(Q.ac,Q.b);sha=hashlib.sha256()
 for start in range(0,len(mon),28):
   R=[];HQ=[]
   for S in mon[start:start+28]:
      H=fmpq_mat(Q.ac,Q.b)
      for u in set(S):
          z=list(S);z.remove(u);z=tuple(z)
          U,V=exact1[u];X,Y=exact2[z]
          H+=exM0[u]*exB2[z]+exM2[z]*exB0[u]+(Q.dyad(U,Y)+Q.dyad(X,V))*Q.B
      HQ.append(H);R.append(Q.vec(Q.mod(H)).entries())
   E=nmod_mat(R,pr).transpose();U=Wi*rows(-E,I);T=E+D*U
   for S,Y,H,W0 in zip(mon[start:start+28],T.transpose().tolist(),HQ,U.transpose().tolist(),strict=True):
      if any(Y):
          bad.append([S,'nonzero residue modulo p']);continue
      w=[fmpq(0)]*Q.d
      try:
        for i,v in zip(ic,W0,strict=True):
            if v:w[i]=fmpq(str(rr(int(v),pr)))
      except ValueError:
        bad.append([S,'rational reconstruction failed']);continue
      X,Y=Q.Coeff(w);H+=Q.QD(X,Y)*Q.B;V=-Q.QI*qrows(H,Q.I)
      if Q.Pq*V+H!=z0:
        bad.append([S,'exact residual failed']);continue
      line=json.dumps(dict(monomial=S,correction=show(w)),separators=(',',':'))+'\n'
      dump.write(line);sha.update(line.encode());good+=1
      stats[str(tuple(sorted(Counter(S).values())))]+=1
   print('finished',min(start+28,len(mon)),'exact',good,'failures',len(bad),'seconds',time.perf_counter()-tick,flush=True)
 dump.close()
 O=dict(source=J['source'],quadratic=path,prime=pr,attempted_cubics=len(mon),exact_verified_cubics=good,monomial_counts=stats,failed_cubics=bad,replayed_tensor_coefficients=good*Q.ac*Q.b,correction_digest=sha.hexdigest(),
    scope='Exact characteristic-zero cubic lifting in the full normalized chart, with every coefficient checked after reconstruction. Cubic order alone is not smoothness.')
 (p/f'F380-ORLY74-FULL-CUBIC-EXACT-LIFT-p{pr}.json').write_text(json.dumps(O,separators=(',',':'))+'\n')
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))
