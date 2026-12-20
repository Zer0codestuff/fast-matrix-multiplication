"""Linear complete regular-z deletion scan for each exact (x,y) in the five-chart."""
from collections import Counter
from itertools import product,combinations
from random import Random
from flint import fmpq,fmpq_mat,fmpq_mpoly_ctx
from F40_cross_group_rank_substitution import cols,rows,ys,null,try_column
from F299_stock_268_oblique_crop_completion import merge,canonical
from F318_double_axis_crop_full_B_border_completion import put_exact
from F258_stock_arithmetic_exact_beam import get
from F382_orly74_mixed_pole_first_saturation_jets import join,matdyad
from F175_r45_independent_receiver_atlas import p
import time,sys,json
def eye(n):return fmpq_mat([[int(i==j)for j in range(n)]for i in range(n)])
def zero(M):return not any(M.entries())
def affine(A,b):
  l=try_column(A,b)
  if l is None:return None,None
  x=fmpq_mat(A.ncols(),1)
  for i,w in l:x[i,0]=w
  return x,null(A)
def run(cert,count):
 tt=time.perf_counter();J=json.loads((p/cert).read_text());K=json.loads((p/J['source']).read_text());q,T=get(J['raw'])
 n=len(T);a,b,c=[len(U)for U in T[0]];A0,B0,C0=[[U[j]for U in T]for j in range(3)]
 goal=matdyad(A0,C0)*fmpq_mat(B0);S=J['C_shift_slots'];L=sum(S,[]);U=[list(range(sum(map(len,S[:i])),sum(map(len,S[:i+1]))))for i in range(3)]
 pr=fmpq_mpoly_ctx.get(('x','y'));cv=lambda L:pr.from_dict({(i,j):fmpq(w)for i,j,w in L})
 A=list(map(cv,K['numerators'][:n*a]));B=list(map(cv,K['numerators'][n*a:n*(a+b)]))
 DA=list(map(cv,J['polynomial_A_denominators']));DEN=cv(K['denominator']);DEL=cv(J['denominator']);W=[list(map(cv,R))for R in J['W_numerators']]
 Dlt=[[fmpq(0)]*c for _ in range(n)]
 for g,V in zip(L,J['C_shift_entries'],strict=True):
   for j,w in V:Dlt[g][j]=fmpq(w)
 H3=[[list(map(cv,R))for R in E]for E in J['E_kernels']]
 rng=Random(389);O=[];stats=Counter()
 menu=[(fmpq(x,y),fmpq(u,v))for (x,y),(u,v)in product([(0,1),(1,1),(-1,1),(1,2),(-1,2),(1,3),(-1,3),(2,3),(-2,3)],repeat=2)]
 for i in range(count):menu.append((fmpq(rng.randrange(-10,11),rng.randrange(1,11)),fmpq(rng.randrange(-10,11),rng.randrange(1,11))))
 # The only extra residual/B-minor divisor outside the A poles is x+y+1.
 from flint import fmpq_poly
 from F353_orly74_nonlinear_arc_all_rational_endpoints import det,primitive
 Z=fmpq_poly([0,1]);Y=fmpq_poly([-1,-1]);W0=[]
 for g in L:
    V=[]
    for f in B[g*b:(g+1)*b]:
       V.append(sum((fmpq(w)*Z**i*Y**j for (i,j),w in f.to_dict().items()),fmpq_poly()))
    if any(V):V=primitive(V)
    W0.append(V)
 samples=[0,1,2,-2,3,fmpq(1,7),fmpq(-2,9)]
 T0=max(((fmpq_mat([[w(u)for w in V]for V in W0]).rank(),u)for u in samples))[1]
 MM=fmpq_mat([[w(T0)for w in V]for V in W0]);ii=ys(MM);jj=ys(cols(MM,ii).transpose());D0=det([[W0[i][j]for j in ii]for i in jj])
 assert D0 and D0(T0)
 # Primitive row removal can hide roots at which a whole row B_g vanishes.
 fullD=fmpq_poly([1])
 for g in L:
    V=[]
    for f in B[g*b:(g+1)*b]:
       V.append(sum((fmpq(w)*Z**i*Y**j for (i,j),w in f.to_dict().items()),fmpq_poly()))
    r=fmpq_poly()
    for w in V:
        if w:r=r.gcd(w)if r else w
    if r:fullD=fullD*r//fullD.gcd(r)
 roots=sorted({v for v,e in (D0*fullD).roots()})
 print('exceptional line generic lower rank',len(ii),'all possible further drop rational roots',[str(x)for x in roots],flush=True)
 O=[]
 for x in sorted(set(roots)|set(samples)):
    y=-x-1;d0=DEN(x,y);d1=DEL(x,y);dv=[u(x,y)for u in DA]
    if not d0 or not d1 or not all(dv):stats['A-chart pole']+=1;continue
    Av=[[w(x,y)*dv[g]/d0 for w in A[g*a:(g+1)*a]]for g in range(n)]
    Bv=fmpq_mat([[w(x,y)/(d0*dv[g])for w in B[g*b:(g+1)*b]]for g in range(n)])
    assert matdyad(Av,C0)*Bv==goal
    Wv=fmpq_mat([[w(x,y)/d1 for w in R]for R in W])
    HR=[];widths=[len(H[0])for H in H3]
    for i,T0 in enumerate(H3):HR.extend([[fmpq(0)]*sum(widths[:i])+[w(x,y)for w in R]+[fmpq(0)]*sum(widths[i+1:])for R in T0])
    H=fmpq_mat(HR);h=H.ncols();I=ys(H.transpose())
    if len(I)!=h:
       stats['H-frame pole']+=1;continue
    K0=rows(H,I).inv()
    BH=K0*rows(rows(Bv,L),I);assert H*BH==rows(Bv,L)
    rank=BH.rank();stats[f'core rank {rank}']+=1
    rec=dict(x=str(x),y=str(y),core_rank=rank)
    print(rec,flush=True)
    if rank==h-1:
       left=null(BH.transpose()).transpose();assert left.nrows()==1
       W0=[cols(Wv,I0)*rows(H,I0)for I0 in U]
       S0=[K0*rows(rows(V0,L),I)for V0 in W0]
       assert all(H*S1==rows(W1,L)for W1,S1 in zip(W0,S0,strict=True))
       Sy=fmpq_mat([(left*R).entries()for R in S0]).transpose()
       xx,N0=affine(Sy,-left.transpose())
       if xx is None:stats['incompatible affine cokernel']+=1
       else:
          stats['compatible affine cokernel equations']+=1
          for z in product(range(h),repeat=N0.ncols()):
             v=xx+N0*fmpq_mat(N0.ncols(),1,list(z));z0=list(v.entries())
             R=eye(h)+sum((m*u for m,u in zip(S0,z0,strict=True)),fmpq_mat(h,h))
             if R.rank()!=h-1:continue
             I0=ys(R);P1=cols(R,I0);J1=ys(P1.transpose());V1=rows(P1,J1).inv()*rows(BH,J1);assert P1*V1==BH
             Cv=[W[:]for W in C0]
             for k,I0 in enumerate(S):
                for i in I0:Cv[i]=[u+z0[k]*v for u,v in zip(Cv[i],Dlt[i],strict=True)]
             D=matdyad(Av,Cv);j=ys(D);W0=cols(D,j);i=ys(W0.transpose());V0=rows(W0,i).inv()*rows(goal,i)
             if W0*V0!=goal:continue
             X=[[Av[g],v,Cv[g]]for g,v in zip(j,V0.tolist(),strict=True)];X,_=merge(X)
             if len(X)<74:
                f=f'2x6x8_m{len(X)}_Q_F391-five-chart-compatible-singularity.txt.gz'
                sha=put_exact(q,X,f);rec['witness']=dict(z=list(map(str,z0)),rank_bound=len(X),file=f,sha=sha)
                print('FOUND',rec['witness'],flush=True)
             break
    O.append(rec)
 D=dict(source=cert,line='x+y+1=0',pinned_minor_degree=D0.degree(),pinned_minor_generic_rank_lower=len(ii),potential_rational_roots=list(map(str,roots)),counts=stats,records=O,seconds=time.perf_counter()-tt)
 (p/'F391-ORLY74-FIVE-CHART-EXCEPTIONAL-LINE.json').write_text(json.dumps(D,separators=(',',':'))+'\n')
 print('complete',D,flush=True)
if __name__=='__main__':run(sys.argv[1],0)
