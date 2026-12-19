"""Arithmetic repricing along exact B-linear/C-rational deformations of rank-63 seeds."""
from collections import Counter,defaultdict
from itertools import product,combinations
from pathlib import Path
from fractions import Fraction
import json,time,sys
from flint import fmpq,fmpq_poly,fmpq_mat
from F199_fixed_A_higher_order_lift import prepare
from F205_multivariate_B_pencil_Krylov import closure
from F40_cross_group_rank_substitution import cols,rows,ys
from F68_block_channel_transfer_scout import check_q
from F176_full_tensor_nine_columns_cross_group import unpack
from F04_materialize_grouped_outer import put
from compose_E20_exact_rectangular import pack
from F175_r45_independent_receiver_atlas import p

def arith(A,B,C):
    # Fixed independent per-term rescaling, transposing C to compute output forms.
    AS=[[(i,x)for i,x in enumerate(z)if x]for z in A];D=[[]for _ in range(len(C[0]))];E=[]
    for j,(b,c) in enumerate(zip(B,C,strict=True)):
       X=Counter(abs(x)for x in b if x);X.update(abs(1/x)for x in c if x)
       q=max(X,key=lambda a:(X[a],a==1,-a))if X else 1
       E.append([(i,x/q)for i,x in enumerate(b)if x])
       for i,x in enumerate(c):
          if x:D[i].append((j,x*q))
    count=tuple(sum(max(0,len(L)-1)for L in R)for R in [AS,E,D]);scales=tuple(sum(abs(x)!=1 for L in R for _,x in L)for R in [AS,E,D])
    return count,scales,[AS,E,D]

def cse(R):
    """Signed add/sub pairs, with cached input scaling by positive magnitude."""
    ref={};I=0;scale=0;add=0;X=[]
    for A in R:
       G={}
       for j,w in A:
          k=(j,abs(w))
          if k not in ref:ref[k]=I;I+=1;scale+=abs(w)!=1
          G[ref[k]]=1 if w>0 else -1
       X.append(G)
    while True:
       D=defaultdict(list)
       for i,A in enumerate(X):
          L=sorted(A)
          for u,v in combinations(L,2):
             D[(u,v,A[u]*A[v])].append(i)
       if not D:break
       h,Q=min(D.items(),key=lambda z:(-len(z[1]),z[0]))
       if len(Q)<2:break
       u,v,k=h
       for i in Q:
          a=X[i].pop(u);b=X[i].pop(v);assert a*b==k
          X[i][I]=a
       I+=1;add+=1
    return add+sum(max(0,len(v)-1)for v in X),scale

def compute(A,B,C):
    ad,s,X=arith(A,B,C);c=[cse(R)for R in X]
    return (sum(x for x,y in c),sum(y for x,y in c)),ad,s

def run(path,prime,menu):
    K,T,d,I,VV,S,gg=prepare(path,prime);q=tuple(K['shape']);A,B,C=d;n=len(T);off=B+C
    A0=[U[0].entries()for U in T];B0=[U[1].entries()for U in T];C0=fmpq_mat([U[2].entries()for U in T])
    U0=fmpq_mat([[A0[g][i]*B0[g][j]for g in range(n)]for i,j in product(range(A),range(B))]);Q0=U0*C0;choose=ys(U0.transpose());assert len(choose)==n;Oi=rows(U0,choose).inv()
    direct=[]
    for a in S:direct.append((f'complement-{a}',cols(VV,[a])))
    for a,b in combinations(S,2):
       for e in (-1,1):direct.append((f'complement-{a}{e:+d}*{b}',cols(VV,[a])+e*cols(VV,[b])))
    if menu>=2:
       for a in range(VV.ncols()):direct.append((f'raw-{a}',cols(VV,[a])))
    OUT=[];ct=Counter();seen=set();start=time.perf_counter();sched=[];old,op0,sc0=compute(A0,B0,C0.tolist());print('baseline',old,op0,sc0,flush=True)
    stamped={};best=old
    for name,X in direct:
       B1=[[X[g*off+i,0]for i in range(B)]for g in range(n)];v=next((x for W in B1 for x in W if x),None)
       if v is None:continue
       sig=tuple(tuple(r/v for r in X)for X in B1)
       if sig in seen:continue
       seen.add(sig);ct['tried nonzero distinct directions']+=1
       U1=fmpq_mat([[A0[g][i]*B1[g][j]for g in range(n)]for i,j in product(range(A),range(B))])
       M=Oi*rows(U1,choose);E=U1-U0*M;K0=closure(C0,[M],[E])
       if K0 is None:continue
       ct['certified rational families']+=1
       F=M.minpoly();r=F.degree();D=fmpq_poly([(-1)**k*F[r-k]for k in range(r+1)]);assert D(0)==1
       V=[C0]
       for j in range(1,r):V.append(-M*V[-1])
       C1=[sum((D[k]*V[j-k]for k in range(j+1)),fmpq_mat(n,C))for j in range(r)]
       coeff=[W.tolist()for W in C1]
       assert all(C1[j]+(M*C1[j-1]if j else fmpq_mat(n,C))==C0*D[j]for j in range(r))
       assert M*C1[-1]==C0*D[r]
       roots={fmpq(j)for j in (-3,-2,-1,1,2,3)if D(j)};poles={z for z,w in D.roots()};roots.update(poles)
       for i in range(n):
          for j in range(B):
             if B1[i][j]:
                for a in (-1,0,1):roots.add((a-B0[i][j])/B1[i][j])
          for j in range(C):
             W=fmpq_poly([R[i][j]for R in coeff])
             if not W:continue
             for a in (-1,0,1):
                F=W-a*D
                if F and F.degree()>0:roots.update(z for z,s in F.roots())
       ct['special arithmetic parameters']+=len(roots)
       win=old;stats=Counter()
       for t in sorted(roots):
          D0=D(t);b1=[[x+t*y for x,y in zip(X,Y,strict=True)]for X,Y in zip(B0,B1,strict=True)]
          if not D0:
             U=U0+t*U1;ix=ys(U);V=cols(U,ix);iy=ys(V.transpose());c1=rows(V,iy).inv()*rows(Q0,iy)
             if V*c1!=Q0:stats['inconsistent poles']+=1;continue
             a0=[A0[i]for i in ix];b1=[b1[i]for i in ix];c1=c1.tolist()
          else:
             a0=A0;c1=[[fmpq(0)for j in range(C)]for i in range(n)]
             for R in reversed(coeff):c1=[[t*x+y for x,y in zip(X,Y,strict=True)]for X,Y in zip(c1,R,strict=True)]
             c1=[[w/D0 for w in X]for X in c1]
          if len(a0)!=n:stats['rank decrease']+=1
          cost,na,ns=compute(a0,b1,c1)
          if (sum(cost),cost)>=(sum(win),win):continue
          win=cost;P=[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(L)if w}for L in G)) for G in zip(a0,b1,c1,strict=True) if all(any(L)for L in G)]
          R,Z=pack(q,P);assert check_q(R,unpack(R,Z))
          rec=dict(direction=name,parameter=str(t),rank=len(Z),shared_signed_add=cost[0],shared_scale=cost[1],naive_add=na,naive_nonunit=ns)
          if (sum(cost),cost)<(sum(best),best):
             best=cost;dest=f'3x3x9_m{len(Z)}_Q_F206-arith-{cost[0]}-{cost[1]}.txt.gz';rec['archive']=dest;rec['raw_sha']=put(p/dest,R,len(Z),iter(Z));print('new best',rec,flush=True)
          sched.append(rec)
       a=dict(direction=name,minpoly_degree=r,params=len(roots),best=win,stats=stats);OUT.append(a);print(a,flush=True)
       (p/f'F206-ARITHMETIC-PENCILS-{Path(path).stem}.json').write_text(json.dumps(dict(records=OUT,improving_candidates=sched,baseline_cse=old,baseline_naive=op0,baseline_scales=sc0,stats=ct,seconds=time.perf_counter()-start,scope='Finite exact tangent rays; each certified rational family uses common invariant-subspace test, resolvent exact identity, coefficient zeros/unity and sampling. Shared signed pairs with cached per-input multiplication scales; constructive upper ledger, not circuit optimality.'),indent=2)+chr(10))
    print(ct,'baseline',old,'best',best,time.perf_counter()-start,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else 65521,int(sys.argv[3])if len(sys.argv)>3 else 1)
