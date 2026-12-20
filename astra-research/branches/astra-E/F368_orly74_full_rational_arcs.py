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
 tick=time.perf_counter();J=json.loads((p/cert).read_text());K=json.loads((p/J['exact_tangent']).read_text())
 pr=J['prime'];Q=Chart(J['source'],pr);n,a,b,c=Q.n,Q.a,Q.b,Q.c
 I=K['pivot_derivative_rows'];ic=K['pivot_derivative_cols']
 D=cols(Q.D,ic);Wi=rows(D,I).inv();D0=nmod_mat(Q.ac,b,pr)
 f=lambda w:rational_mod(fmpq(w),pr)
 basis=[[f(w)for w in load_sparse(L,Q.d)]for L in J['chart_basis']];d=len(basis)
 Z=nmod_mat(len(J['normal_modular_row_indices']),len(J['monomials']),pr)
 for g,w in J['normal_modular_basis']:Z[g//Z.ncols(),g%Z.ncols()]=int(w)
 if mode=='pure':menu=[{i:1}for i in range(d)]
 elif mode=='mixed':
    menu=[{i:1,j:e}for i,j in combinations(range(d),2)for e in [-1,1]if J['tags'][i][0]!=J['tags'][j][0]]
 elif mode=='allpairs':
    menu=[{i:1,j:e}for i,j in combinations(range(d),2)for e in [-1,1]]
 else:menu=[{int(i):int(w) for i,w in (item.split(':')for item in mode.split(','))}]
 def coe(U,V,W):return list(map(int,U.entries()))+list(map(int,V.entries()))+list(map(int,W.entries()))
 def dirs(U):return cols(nmod_mat([[(sum(u[i]*basis[i][j]for i in u))%pr for j in range(Q.d)]for u in U],pr).transpose(),[0]).entries()
 def compatible(U):
    P=nmod_mat([[U.get(i,0)*U.get(j,0)%pr]for i,j in J['monomials']],pr)
    return not nok(Z*P)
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
 fn=p/f'F368-ORLY74-FULL-RATIONAL-ARCS-{mode}-k{dep}.json'
 for u in menu:
    if not compatible(u):
       H['nonzero normal quadratic']+=1;continue
    U,V=Q.Coeff(dirs([u]));M=Q.MD(U,V)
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
    fn.write_text(json.dumps(dict(source=J['source'],certificate=cert,arcs=R,counts=H,seconds=time.perf_counter()-tick),separators=(',',':'))+'\n')
 print('complete',H,time.perf_counter()-tick,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),sys.argv[3])
