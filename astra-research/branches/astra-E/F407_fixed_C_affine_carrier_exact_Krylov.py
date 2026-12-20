"""Find simultaneous higher-dimensional affine A carriers after the exact quadratic census."""
from itertools import product,combinations_with_replacement
from collections import Counter
from random import Random
from flint import fmpq,fmpq_mat,nmod_mat
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys
from F205_multivariate_B_pencil_Krylov import closure
from F175_r45_independent_receiver_atlas import p
import time,sys,json
def run(path):
 tt=time.perf_counter();J=json.loads((p/path).read_text());K=json.loads((p/J['source']).read_text());V=json.loads((p/'F331-ORLY74-FIXED-LEG-TANGENT-2-p65521.json').read_text())
 q,T=get(V['stock']);A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);a,b,c=[len(U[0])for U in (A,B,C)]
 P=fmpq_mat([[A[g][i]*C[g][j]for g in range(n)]for i,j in product(range(a),range(c))]);B0=fmpq_mat(B)
 I=ys(P.transpose());PI=rows(P,I).inv();D=sorted(set(range(a*c))-set(I));PD=rows(P,D)
 first=[next(i for i,w in enumerate(U)if w)for U in A];ids0=[(t,j,i)for t in range(n)for j,k in ((0,a),(1,b))for i in range(k)if j or i!=first[t]]
 A1=[]
 for k in K['known_tangent_slots']:
    U=fmpq_mat(n,a)
    for i,w in V['exact_tangent'][k]:
       u,j,t=ids0[i]
       if j==0:U[u,t]=w
    A1.append(U)
 def ctl(W):
      U=fmpq_mat([[W[g,i]*C[g][j]for g in range(n)]for i,j in product(range(a),range(c))])
      M=PI*rows(U,I);E=rows(U,D)-PD*M
      assert not any((E*B0).entries())
      return E,M
 ms=[ctl(U)for U in A1];r0=len(ms);assert r0==15;eye=fmpq_mat([[int(i==j)for j in range(n)]for i in range(n)])
 O=[];stats=Counter();rng=Random(407)
 for nr,R in enumerate(J['carriers']):
    if R['status']!='quadratic-zero linear carrier':continue
    V=[list(map(fmpq,U))for U in R['ambient_tangent_basis']];r=len(V)
    rA=[sum((x*W for x,W in zip(U,A1,strict=True)if x),fmpq_mat(n,a))for U in V]
    E=[sum((x*W[0]for x,W in zip(U,ms,strict=True)if x),fmpq_mat(len(D),n))for U in V]
    M=[sum((x*W[1]for x,W in zip(U,ms,strict=True)if x),fmpq_mat(n,n))for U in V]
    rec=dict(index=nr,dimension=r)
    if r0<=0:break
    for z in [(fmpq(i+1,i+5)for i in range(r))]+[tuple(fmpq(rng.randrange(-3,4),rng.randrange(2,7))for i in V)for _ in range(4)]:
       z=tuple(z)
       A0=eye+sum((x*W for x,W in zip(z,M,strict=True)if x),fmpq_mat(n,n))
       if not A0.det():continue
       K0=sum((x*W for x,W in zip(z,E,strict=True)if x),fmpq_mat(len(D),n))
       if any((K0*(A0.inv()*B0)).entries()):
           rec['rejected_by_rational_sample']=list(map(str,z));stats['rational negative']+=1;break
    if 'rejected_by_rational_sample' not in rec:
       L0=closure(B0,M,E)
       if L0 is not None:
         rec.update(exact=True,Krylov_dimension=L0.ncols(),directions=[[[str(w)for w in V]for V in W.tolist()]for W in rA])
         stats[f'exact dimension {r}']+=1
       else:stats['still possible unordered cancellation']+=1
    O.append(rec)
    print({k:v if k!='directions'else len(v)for k,v in rec.items()},time.perf_counter()-tt,flush=True)
 out=dict(source=path,counts=stats,carriers=O,seconds=time.perf_counter()-tt)
 (p/'F407-ORLY74-FIXED-C-AFFINE-CARRIER-KRYLOV.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
 print('complete',stats,time.perf_counter()-tt,flush=True)
if __name__=='__main__':run(sys.argv[1])
