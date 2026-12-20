"""Simultaneous A/C rational arcs, with all normalized B factors solved exactly."""
from collections import Counter,defaultdict
from itertools import product,combinations
from flint import nmod_mat,fmpq_poly,fmpq
from F366_orly74_full_exact_tangent import Chart,rows,cols,load_sparse
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod
from F253_pair_split_coordinate_pade import per_coordinate
from F175_r45_independent_receiver_atlas import p
import json,time,sys
def nok(X):return any(X.entries())
def run(cert,dep,mode):
 tick=time.perf_counter();K=json.loads((p/cert).read_text());pr=K['modulus'];Q=Chart(K['source'],pr);n,a,b,c=Q.n,Q.a,Q.b,Q.c
 from F40_cross_group_rank_substitution import null as qnull
 from F207_reconstruct_exact_nonlinear_rank63_curves import pv
 from flint import fmpq_mat
 I=K['pivot_derivative_rows'];ic=K['pivot_derivative_cols']
 D=cols(Q.D,ic);Wi=rows(D,I).inv();D0=nmod_mat(Q.ac,b,pr)
 f=lambda w:rational_mod(fmpq(w),pr)
 base=[load_sparse(K['tangent'][i],Q.d)for i in K['gauge_extra_tangent_ids']]
 X=fmpq_mat(base).transpose();idx={z:i for i,z in enumerate(Q.vars)};gp,hp=33,49
 assert Q.A.tolist()[gp]==Q.A.tolist()[hp]
 S=fmpq_mat([[int(z==(gp,0,i))-int(z==(hp,0,i))for z in Q.vars]for i in range(a)]);Y=S*X
 assert Y.rank()==5
 L=Q.mod(S);R=Q.mod(Y);ii=pv(R);jj=pv(cols(R,ii).transpose());R0=Q.mod(X)*cols(nmod_mat([[int(i==j)for j in range(X.ncols())]for i in range(X.ncols())],pr),ii);Q0=rows(cols(R,ii),jj).inv()
 N=qnull(Y);VV=X*N
 basis=Q.mod(VV);d=basis.ncols();assert d==15
 if mode=='pure':menu=[{i:1}for i in range(d)]
 elif mode=='pairs':menu=[{i:1,j:e}for i,j in combinations(range(d),2)for e in [-1,1]]
 else:menu=[{int(i):int(w) for i,w in (item.split(':')for item in mode.split(','))}]
 def coe(U,V,W):return list(map(int,U.entries()))+list(map(int,V.entries()))+list(map(int,W.entries()))
 def dirs(U):return (basis*nmod_mat(d,1,[U[0].get(i,0)%pr for i in range(d)],pr)).entries()
 def compatible(U):return True
 def replay(den,T):
    A=[[ (i,w)for i,w in enumerate(T[g*a:(g+1)*a])if w]for g in range(n)]
    B=[[ (i,w)for i,w in enumerate(T[n*a+g*b:n*a+(g+1)*b])if w]for g in range(n)]
    C=[[ (i,w)for i,w in enumerate(T[n*(a+b)+g*c:n*(a+b)+(g+1)*c])if w]for g in range(n)]
    Y=defaultdict(fmpq_poly)
    for U,V,W in zip(A,B,C,strict=True):
       for (i,u),(j,v),(k,w)in product(U,V,W):Y[i,j,k]+=u*v*w
    q=Q.q;goal={(i*q[1]+j,j*q[2]+k,k*q[0]+i):den**3 for i,j,k in product(*map(range,q))}
    return {i:w for i,w in Y.items()if w}==goal,len(Y)
 R=[];H=Counter()
 fn=p/f'F443-ORLY74-A-LOCKED-RATIONAL-ARCS-{mode}-k{dep}.json'
 if fn.exists():
    old=json.loads(fn.read_text());R=old["arcs"];H.update(old["counts"]);menu=menu[len(R):]
 for u in menu:
    if not compatible(u):
       H['nonzero normal quadratic']+=1;continue
    U,V=Q.Coeff(dirs([u]));assert U.tolist()[gp]==U.tolist()[hp];M=Q.MD(U,V)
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
       hx=nmod_mat(Q.d,1,hx,pr);hx-=R0*(Q0*rows(L*hx,jj));assert not nok(L*hx)
       U,V=Q.Coeff(hx.entries());M=Q.MD(U,V);assert U.tolist()[gp]==U.tolist()[hp]
       B=Q.PI*rows(T-M*Q.Bm,Q.I)
       assert Q.P*B+M*Q.Bm==T
       AS.append(U);CS.append(V);BS.append(B);MS.append(M+M2);S.append(coe(U,B,V))
    h=dict(direction=u,formal_order=len(S)-1)
    H[f'formal order {len(S)-1}']+=1
    if len(S)>20:
       v=(min((len(S)-5)//2,14),)*2
       P,inf=per_coordinate(S,pr,*v);h['pade']=inf
       if P:
          den,T=P
          h['exact'],h['exact_replay_touched_rows']=replay(den,T)
          if h['exact']:h.update(denominator=[str(w)for w in den.coeffs()],numerators=[[[i,str(w)]for i,w in enumerate(x.coeffs())if w]for x in T])
    R.append(h)
    print({k:v if k!='numerators'else len(v)for k,v in h.items()},time.perf_counter()-tick,flush=True)
    fn.write_text(json.dumps(dict(source=K['source'],certificate=cert,arcs=R,counts=H,seconds=time.perf_counter()-tick),separators=(',',':'))+'\n')
 print('complete',H,time.perf_counter()-tick,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),sys.argv[3])
