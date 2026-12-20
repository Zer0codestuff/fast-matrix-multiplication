"""Find new rank-one dyads in the exact Orly74 pair span via every projective factor pair."""
from collections import Counter,defaultdict
from itertools import product,combinations
from random import Random
from flint import fmpq,fmpq_mat,nmod_mat
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys,null
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod,pv
from F318_double_axis_crop_full_B_border_completion import put_exact
from F299_stock_268_oblique_crop_completion import canonical
from F175_r45_independent_receiver_atlas import p
import json,time,sys,hashlib
def run(fn,fix,limit):
   tt=time.perf_counter();q,T=get(fn);r=len(T);other=[j for j in range(3)if j!=fix];a0,b0=other
   A,B,C=[[U[j]for U in T]for j in (a0,b0,fix)];a,b,c=[len(U[0])for U in (A,B,C)]
   O=fmpq_mat([[A[g][i]*C[g][j]for g in range(r)]for i,j in product(range(a),range(c))]);B0=fmpq_mat(B);I=ys(O.transpose());OI=rows(O,I).inv()
   J=sorted(set(range(a*c))-set(I));N=rows(O,J);pr=65521
   def mb(V):
      U=fmpq_mat(a*c,a)
      for i,j in product(range(a),range(c)):U[i*c+j,i]=V[j]
      g=OI*rows(U,I);return rows(U,J)-N*g,g
   P=[mb(V)for V in C];Q=[nmod_mat(U.nrows(),U.ncols(),[rational_mod(w,pr)for w in U.entries()],pr)for U,V in P]
   old={(canonical(U)[0],canonical(V)[0])for U,V in zip(A,C,strict=True)};found={};pairs=list(combinations(range(r),2));stats=Counter();s0=Counter();cache=[]
   def emit(i,j,z,U=None):
      if U is None:U=null(P[i][0]+z*P[j][0])
      if not U.ncols():return
      c0=[x+z*y for x,y in zip(C[i],C[j],strict=True)];c1,h=canonical(c0)
      G=(P[i][1]+z*P[j][1])*U
      for t,(a0,q0)in enumerate(zip(U.transpose().tolist(),G.transpose().tolist(),strict=True)):
         a1,w=canonical(a0);key=a1,c1
         if key in old or key in found:continue
         found[key]=dict(A=list(map(str,a1)),C=list(map(str,c1)),span=list(map(str,q0)),pencil=(i,j),param=str(z));stats['new rank-one rays']+=1
   for i,j in pairs[:limit or len(pairs)]:
      # s=0 is the stock i endpoint. A full-size minor found at any
      # rational s0 bounds every genuine exceptional parameter on that pencil.
      m0=None
      for z in [1,-1,2,-2,3]:
         M=Q[i]+z*Q[j];k=pv(M.transpose())
         if len(k)==a:m0=(z,k);break
      if m0 is not None:
         z,k=m0
         X=rows(P[i][0],k)+z*rows(P[j][0],k);assert X.det()
         Y=X.inv()*rows(P[j][0],k)
         # det(X+(t-z)P_j)=det X det(I+(t-z)Y).
         roots={fmpq(z)-1/w for w,m in Y.charpoly().roots()if w}
         s0[len(roots)]+=1
         for h in roots:
            if h:emit(i,j,h)
      else:
         # Exact generic rank of a 1D pencil, via enough samples to exceed
         # the maximum possible degree of every full-size minor.
         K0=None
         for t in range(1,a+2):
            R0=P[i][0]+t*P[j][0];R1=ys(R0);w=len(R1)
            if K0 is None or w>K0[0]:K0=(w,t,R1,ys(cols(R0,R1).transpose()))
            if w==a:break
         w,z,H,I0=K0;V0=rows(cols(P[i][0],H),I0);V1=rows(cols(P[j][0],H),I0);Z=(V0+z*V1).inv()*V1
         roots={fmpq(z)-1/v for v,m in Z.charpoly().roots()if v}
         stats[f'generic_rank_{w}']+=1
         if w<a:
            cache.append((i,j,w,[[str(x)for x in V]for V in [H,I0]]))
            # Generic rank-one rays are many; record small finite controls.
            roots.update([fmpq(v)for v in [1,-1,2,-2,3]])
         for h in roots:
            if h:emit(i,j,h)
      stats['exact projective pair pencils']+=1
      if stats['exact projective pair pencils']%400==0:print(stats,'rays',len(found),'sec',time.perf_counter()-tt,flush=True)
   W=dict(stock=fn,fix=fix,pencils=len(pairs),stats=stats,rational_minor_root_hist=s0,continuous_pencils=cache,new_rank_one_rays=list(found.values()),seconds=time.perf_counter()-tt,
    scope='All rational exceptional parameters on each full-rank projective pair pencil are among exact reciprocal eigenvalues of one nonsingular selected minor. Nonfull generic pencils are separate continuous loci (finite samples only). No completeness outside the source ray-pair lines.')
   (p/f'F348-ORLY74-DYAD-SPAN-PROJECTIVE-PENCILS-LEG{fix}.json').write_text(json.dumps(W,separators=(',',':'))+'\n');print({k:v if k not in ('continuous_pencils','new_rank_one_rays')else len(v)for k,v in W.items()},flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
