"""A true transverse locked fixed-C rational curve at a noncentral A9 point, if it lifts."""
from flint import fmpq as Q,fmpq_poly as P,fmpq_mat as M,nmod_mat
from F258_stock_arithmetic_exact_beam import get
from F382_orly74_mixed_pole_first_saturation_jets import matdyad
from F40_cross_group_rank_substitution import cols as QC,rows as QR,ys
from F366_orly74_full_exact_tangent import Chart,rows,cols
from F318_double_axis_crop_full_B_border_completion import put_exact
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod,pv
from F193_nine_column_exact_tangent_lift import rr
from F253_pair_split_coordinate_pade import per_coordinate
from collections import defaultdict
from itertools import product
import random,time,gzip,json,sys

def run(seed,dep):
 clock=time.perf_counter();J=json.load(gzip.open('F458-ORLY74-A-LOCKED-EXACT-14-DIMENSIONAL-WITNESS.json.gz','rt'));q,T=get(J['source']);A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);a,b,c=map(len,T[0]);conv=lambda X:[[list(map(Q,v))for v in U]for U in X];A0=conv(J['A_directions']);I=J['pivot_rows'];F0=matdyad(A,C);goal=F0*M(B);rng=random.Random(seed)
 form=[Q(t)for t in ('-1','1','-1/2','1/2','-1/3','1/3','-2','2')]
 for at in range(50):
   x=[rng.choice(form)for _ in range(len(A0))];A1=[[u+sum(t*V[g][i]for t,V in zip(x,A0,strict=True))for i,u in enumerate(U)]for g,U in enumerate(A)]
   F=matdyad(A1,C);L=QR(F,I)
   if not L.det():continue
   B1=L.inv()*QR(goal,I);assert F*B1==goal;break
 else:raise RuntimeError('No valid generic center')
 base=f'2x6x8_m74_Q_F467-A-locked-center-seed{seed}.txt.gz';sh=put_exact(q,[[u,v,w]for u,v,w in zip(A1,B1.tolist(),C,strict=True)],base)
 import F366_orly74_full_exact_tangent as core
 saved_get=core.get
 core.get=lambda fn:(q,[[u,v,w]for u,v,w in zip(A1,B1.tolist(),C,strict=True)])if fn==base else saved_get(fn)
 pr=(1<<61)-1;Q0=Chart(base,pr);core.get=saved_get;rmap={t:k for k,t in enumerate(Q0.vars)};g,h=J['packet'];assert Q0.A.tolist()[g]==Q0.A.tolist()[h];ids=[(t,j,i)for t,j,i in Q0.vars if j==0 and t!=h];W=nmod_mat(Q0.d,len(ids),pr)
 for e,(t,j,i)in enumerate(ids):
   W[rmap[t,j,i],e]=1
   if t==g:W[rmap[h,j,i],e]=1
 D=Q0.D*W;K0,k=D.nullspace();K=cols(K0,range(k));
 print('center',seed,list(map(str,x)),'fixed-C locked tangent',k,'Jac',D.nrows(),D.ncols(),time.perf_counter()-clock,flush=True)
 a0=Q0.A.tolist();c0=Q0.C.tolist();m=len(inds:=ids)
 def norm(U):return [U[t,i]-U[t,Q0.lock[0][t]]*Q0.A[t,i]/Q0.A[t,Q0.lock[0][t]]for t,j,i in ids]
 def physical_GL():
   out=[];dim=q[1]
   for i,j in product(range(dim),repeat=2):
      V=M(n,a)
      for g0 in range(n):
         for u in range(q[0]):V[g0,u*dim+i]=Q0.A[g0,u*dim+j]
      out.append(norm(V))
   return out
 raw=[*physical_GL(),*[norm(M(V))for V in A0]];G=nmod_mat([[rational_mod(w,pr)for w in v]for v in raw],pr).transpose();gd=G.rank();assert not any((D*G).entries());
 V=nmod_mat(m,G.ncols()+K.ncols(),[u for x0,y0 in zip(G.tolist(),K.tolist(),strict=True)for u in x0+y0],pr);IX=pv(V);extras=[i-G.ncols()for i in IX if i>=G.ncols()];print('tangent transverse to old family',extras,'old rank',gd,flush=True)
 Jr=pv(D);D1=cols(D,Jr);Ir=pv(D1.transpose());WI=rows(D1,Ir).inv();Dphys=nmod_mat(Q0.ac,b,pr)
 def coeff(V):return Q0.Coeff((W*V).entries())[0]
 def coe(U,V):return list(map(int,U.entries()))+list(map(int,V.entries()))
 def replay(den,T):
    A=[[ (i,w)for i,w in enumerate(T[g*a:(g+1)*a])if w]for g in range(n)]
    B=[[ (i,w)for i,w in enumerate(T[n*a+g*b:n*a+(g+1)*b])if w]for g in range(n)]
    C=[[(i,w)for i,w in enumerate(V)if w]for V in c0];H=defaultdict(P)
    for X,Y,Z in zip(A,B,C,strict=True):
       for (i,u),(j,v),(k,w)in product(X,Y,Z):H[i,j,k]+=u*v*w
    return {i:w for i,w in H.items()if w}=={(i*q[1]+j,j*q[2]+k,k*q[0]+i):den**2 for i,j,k in product(*map(range,q))}
 records=[]
 for ii in extras:
    w=cols(K,[ii]);AO=coeff(w);M0=Q0.dyad(AO,Q0.Cm);B0=-Q0.PI*rows(M0*Q0.Bm,Q0.I);assert Q0.P*B0+M0*Q0.Bm==Dphys
    AS=[Q0.Am,AO];BS=[Q0.Bm,B0];MS=[Q0.P,M0];S0=[coe(Q0.Am,Q0.Bm),coe(AO,B0)]
    for l in range(2,dep+1):
       T0=-sum((MS[j]*BS[l-j]for j in range(1,l)),Dphys);z=Q0.vec(T0);v=WI*rows(z,Ir)
       if D1*v!=z:break
       hq=nmod_mat(m,1,pr)
       for j,w in zip(Jr,v.entries(),strict=True):hq[j,0]=w
       A2=coeff(hq);M2=Q0.dyad(A2,Q0.Cm);B2=Q0.PI*rows(T0-M2*Q0.Bm,Q0.I);assert Q0.P*B2+M2*Q0.Bm==T0
       MS.append(M2);AS.append(A2);BS.append(B2);S0.append(coe(A2,B2))
    rec=dict(index=ii,formal_order=len(S0)-1);v=(min((len(S0)-5)//2,15),)*2
    if len(S0)>20:
      H,info=per_coordinate(S0,pr,*v);rec['pade']=info
      if H:
       den,U=H;rec['exact']=replay(den,U)
       if rec['exact']:rec.update(denominator=[str(w)for w in den.coeffs()],numerators=[[[i,str(w)]for i,w in enumerate(v.coeffs())if w]for v in U])
    records.append(rec);print({k:v if k!='numerators'else len(v)for k,v in rec.items()},time.perf_counter()-clock,flush=True)
 out=dict(source=base,sha=sh,seed=seed,center_controls=list(map(str,x)),actual_center=J['source'],fixed_C_locked_tangent=k,old_rank=gd,extras=records,scope='At one exact noncentral point of known 9A family only. Transverse rational arc is genuine if exact; does not yet prove existence at a generic point over the full parameter field.')
 open(f'F467-ORLY74-A-LOCKED-TRANSVERSE-seed{seed}.json','w').write(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
