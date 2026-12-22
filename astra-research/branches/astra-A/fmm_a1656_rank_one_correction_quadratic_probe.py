"""Uniform off-intersection equations: rank-two 3x3 skew coefficient update."""
from pathlib import Path
import itertools as it,json,random,collections as co,sys
import sympy as sp
from flint import nmod_mat as Mat,nmod_mpoly_ctx
from fmm_a1631_double_L_full_wedge_balanced_bidegree import det
p=1009
def main(i):
 D=json.loads(Path('FMM-A1655-single-hyperplane-rankone-slice-inventory.json').read_text());J=json.loads(Path('FMM-A1647-independent-double-ray-bilinear-replay.json').read_text())
 t=D[i];rr=random.Random(631594+i)
 def rv(Q):return int(Q.p)*pow(int(Q.q),-1,p)%p
 X=[Mat([[rv(sp.Rational(z))for z in v]for v in A],p)for A in t['slice_basis']]
 phi=J[i//2]['forms'][1-t['j']];f0=t['hyperplane'];H=sum((z*A for z,A in zip(phi,X)),Mat(8,8,p));assert H.rank()==1
 B0=sp.Matrix([f0,phi]);sol=B0.gauss_jordan_solve(sp.Matrix([0,1]),freevar=True)
 bb=sol[0].subs({x:0 for x in sol[1]});U0=sp.Matrix.hstack(bb,*B0.nullspace())
 U=[[rv(z)for z in row]for row in U0.tolist()]
 C3=nmod_mpoly_ctx.get(('F','X','Y'),p);F,X1,Y=C3.gens()
 C6=nmod_mpoly_ctx.get(tuple('v'+str(j)for j in range(6)),p);Z=C6.gens()
 mon=[(0,)*6]+[tuple(int(j==i)for j in range(6))for i in range(6)]+[tuple(int(j==i)+int(j==k)for j in range(6))for i,k in it.combinations_with_replacement(range(6),2)]
 def vec(f):
    return [sum(a*r for a,r in zip(f,u))%p for u in zip(*U)]
 def pol(f):
    x=vec(f);return x[0]+sum(a*v for a,v in zip(x[1:],Z))
 def rng():return [rr.randint(-2,2)for _ in range(8)]
 def at(f,M,n):return sum((a*m for a,m in zip(f,M)),Mat(n,n,p))
 def proj(A,r,c):return Mat([[int(A[i,j])for j in range(8)if j!=c]for i in range(8)if i!=r],p)
 answer=[]
 for r,c in [(r,c)for r,c in it.product(range(8),repeat=2)]:
    M=[proj(z,r,c)for z in X];T=proj(H,r,c)
    fs=[f for f in (rng()for _ in range(14))if at(f,M,7).det()]
    if not fs:continue
    print(i,'chart',r,c,'refs',len(fs),'Hrank',T.rank(),flush=True)
    records=[];bank=[];rows=[]
    def rank_rows(A):return Mat(A,p).rank()if A else 0
    refs=[]
    for f in fs:
       G=at(f,M,7).inv();W=T*G;h=sum(int(W[j,j])for j in range(7))%p
       s=vec(f);refs.append([1-h*s[0],*[-h*z for z in s[1:]]])
    badr=rank_rows([row[1:]for row in refs]);aug=rank_rows(refs)
    print(i,'reference common singularity',badr,aug,flush=True)
    for f in fs[:5]:
       G=at(f,M,7).inv();W=T*G;h=sum(int(W[j,j])for j in range(7))%p
       div=(1-h*F)**3
       assert W.rank()<=1
       for _ in range(5):
          u,v=rng(),rng();A=at(u,M,7)*G;B=at(v,M,7)*G
          D0=A*B-B*A;X0=W*B-B*W;Y0=A*W-W*A;F0=A*W*B-B*W*A
          W0=[[int(D0[j,k])*(1-h*F)+int(F0[j,k])*F-int(X0[j,k])*X1-int(Y0[j,k])*Y for k in range(7)]for j in range(7)]
          order=list(it.product(it.combinations(range(7),5),repeat=2));rr.shuffle(order)
          xx,yy,zz=pol(f),pol(u),pol(v)
          for rr0,cc0 in order[:120]:
             num=det([[W0[j][k]for k in cc0]for j in rr0],C3)
             if not num:continue
             Q,rem=divmod(num,div)
             assert not rem and Q.total_degree()<=2
             A2=sum(int(a)*xx**i*yy**j*zz**k for (i,j,k),a in Q.to_dict().items());P=A2.to_dict()
             row=[int(P.get(m,0))for m in mon]
             if rank_rows(bank+[row])==len(bank):continue
             bank.append(row);records.append(dict(f=f,u=u,v=v,rs=rr0,cs=cc0))
             if len(bank)==28:break
          if len(bank)==28:break
       if len(bank)==28:break
    print(i,'quadratic rank',len(bank),'constant in span',rank_rows(bank+[[1]+[0]*27])==len(bank),flush=True)
    if bank:answer.append(dict(r=r,c=c,fs=fs,refs=refs,ref_rank=badr,ref_aug=aug,quadratics_rank=len(bank),cert=records,bank=bank,
              constant=(rank_rows(bank+[[1]+[0]*27])==len(bank)),columns=mon,affine_basis=U))
    if len(bank)>=18 or len(answer)>=4:break
 with Path(f'FMM-A1656-rank-one-correction-quadratic-probe-{i}.json').open('x')as file:json.dump(answer,file,indent=2)
if __name__=='__main__':main(int(sys.argv[1]))
