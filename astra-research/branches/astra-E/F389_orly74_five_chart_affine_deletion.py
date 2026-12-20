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
 for x,y in dict.fromkeys(menu):
    d0=DEN(x,y);d1=DEL(x,y);dv=[u(x,y)for u in DA]
    if not d0 or not d1 or not all(dv):stats['A-chart pole']+=1;continue
    Av=[[w(x,y)*dv[g]/d0 for w in A[g*a:(g+1)*a]]for g in range(n)]
    Bv=fmpq_mat([[w(x,y)/(d0*dv[g])for w in B[g*b:(g+1)*b]]for g in range(n)])
    assert matdyad(Av,C0)*Bv==goal
    Wv=fmpq_mat([[w(x,y)/d1 for w in R]for R in W])
    HR=[];widths=[len(H[0])for H in H3]
    for i,T0 in enumerate(H3):HR.extend([[fmpq(0)]*sum(widths[:i])+[w(x,y)for w in R]+[fmpq(0)]*sum(widths[i+1:])for R in T0])
    H=fmpq_mat(HR);h=H.ncols();I=ys(H.transpose())
    if len(I)!=h:stats['H-frame pole']+=1;continue
    K0=rows(H,I).inv()
    BH=K0*rows(rows(Bv,L),I);assert H*BH==rows(Bv,L)
    if BH.rank()!=h:stats['non-full B core rank']+=1;continue
    # T_i=W_i H_i (all output rows in B-factor index) and R_i=H^{-1}j_L T_i.
    W0=[cols(Wv,I0)*rows(H,I0)for I0 in U]
    S0=[K0*rows(rows(V0,L),I)for V0 in W0]
    assert all(H*S1==rows(W1,L)for W1,S1 in zip(W0,S0,strict=True))
    hc=ys(BH);Bi=cols(BH,hc).inv();weights=cols(Bv,hc)*Bi
    # Each candidate either has no solution, or an affine solution set in
    # the 3 C parameters. det(I+sum z_i S_i) has degree <=h; grid tests on
    # h+1 nodes per free coordinate are complete for nonvanishing.
    es=eye(h);found=[]
    for g in range(n):
       w=rows(weights,[g]);B1=rows(Bv,[g])
       if w*BH!=B1:stats['outside B coefficient support']+=1;continue
       M=fmpq_mat([ (rows(Y,[g])-w*X).entries() for X,Y in zip(S0,W0,strict=True)]).transpose()
       xx,N0=affine(M,w.transpose())
       if xx is None:stats['affine deletion impossible']+=1;continue
       stats['affine deletion spaces']+=1
       for z in product(range(h+1),repeat=N0.ncols()):
          v=xx+N0*fmpq_mat(N0.ncols(),1,list(z));z0=list(v.entries())
          R=es+sum((m*u for m,u in zip(S0,z0,strict=True)),fmpq_mat(h,h))
          if not R.det():continue
          B1=Bv-sum((m*u for m,u in zip(W0,z0,strict=True)),fmpq_mat(n,h))*R.inv()*BH
          assert not any(rows(B1,[g]).entries())
          Cv=[W[:]for W in C0]
          for k,I0 in enumerate(S):
             for i in I0:Cv[i]=[u+z0[k]*v for u,v in zip(Cv[i],Dlt[i],strict=True)]
          assert matdyad(Av,Cv)*B1==goal
          X=[[Av[i],u,Cv[i]]for i,u in enumerate(B1.tolist())];X,_=merge(X)
          fn=f'2x6x8_m{len(X)}_Q_F389-five-chart-affine-deletion-{len(O)}-{len(found)}.txt.gz';sha=put_exact(q,X,fn)
          found.append(dict(g=g,z=list(map(str,z0)),rank_bound=len(X),archive=fn,raw_sha256=sha));print('FOUND',found[-1],time.perf_counter()-tt,flush=True)
          break
       else:stats['deletion space wholly singular']+=1
    O.append(dict(x=str(x),y=str(y),found=found));stats['regular A points']+=1
    dest=p/'F389-ORLY74-FIVE-CHART-AFFINE-DELETION-RESULT.json'
    dest.write_text(json.dumps(dict(source=cert,counts=stats,records=O,seconds=time.perf_counter()-tt,scope='For every listed generic (x,y) point, exhaustive all rational z in the regular Schur domain for a zero B factor. Singular parameters and zero C/A or two-factor merges are not covered. No global exclusion.'),separators=(',',':'))+'\n')
 print('complete',stats,time.perf_counter()-tt,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))
