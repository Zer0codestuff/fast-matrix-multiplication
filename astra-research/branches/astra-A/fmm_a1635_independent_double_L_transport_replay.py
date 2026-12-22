"""Orthogonal audit of A1634: exact polynomial Bareiss + adjugate polar intersections."""
from pathlib import Path
import itertools as it,json,hashlib,collections as co
import sympy as sp
from flint import fmpq as Q,fmpq_mat as Mat,fmpq_mpoly_ctx
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import marginal_pivots

def pdet(A,C):
 A=[r[:]for r in A];n=len(A);b=C.constant(1);s=1
 for i in range(n-1):
   k=next((k for k in range(i,n)if A[k][i]),None)
   if k is None:return C.constant(0)
   if k!=i:A[k],A[i]=A[i],A[k];s=-s
   w=A[i][i]
   for j in range(i+1,n):
      for l in range(i+1,n):
         q,r=divmod(A[j][l]*w-A[j][i]*A[i][l],b)
         assert not r
         A[j][l]=q
      A[j][i]=C.constant(0)
   b=w
 return s*A[-1][-1]

def polars(A):
 def coef(i,j):
    return (-1)**(i+j)*Mat([[A[k,l]for l in range(6)if l!=j]for k in range(6)if k!=i]).det()
 assert not A.det()
 i,j=next((i,j)for i,j in it.product(range(6),repeat=2)if coef(i,j))
 R=[coef(i,k)for k in range(6)];L=[coef(k,j)for k in range(6)]
 assert A*Mat([[a]for a in R])==Mat(6,1) and Mat([L])*A==Mat(1,6)
 return L,R

def upper(H):
 _,S=read('FMM-A1457-full-r153-core-variant-0.json');R=S[-14:]
 A=json.loads(Path('FMM-A1454-cyclic-seven-surgery-result.json').read_text());L=dict(A['formula'][0][2]);P=marginal_pivots(tensor(R));U=[]
 for h in range(3):
    v=sp.Matrix([sp.Rational(L.get(i,0))for i in P[h]])
    if h==2:v=-v
    k=next(k for k,u in enumerate(v)if u)
    B=[list(map(lambda w:Q(str(w)),r))for r in sp.Matrix.hstack(*(sp.eye(9)[:,j]for j in range(9)if j!=k),v).tolist()]
    M=Mat(B)
    W=M.solve(Mat([[Q(str(R[j][h].get(P[h][i],0)))for j in range(14)]for i in range(9)]))
    U.append(W)
 rec=co.Counter()
 lost=[[j for j in range(14)if all(not U[h][i,j]for i in range(8))]for h in range(3)]
 for j in range(14):
    for (a,b,c) in it.product(range(9),repeat=3):
       z=U[0][a,j]*U[1][b,j]*U[2][c,j]
       if z:rec[a,b,c]+=z
 assert {k:str(v)for k,v in rec.items()if v}=={k:str(v)for k,v in H.items()if v}
 assert len({*it.chain(*lost)})==3 and all(len(m)==1 for m in lost)
 return lost

def main():
 H=exact();del H[(9,9,9)];lost=upper(H);C=fmpq_mpoly_ctx.get(tuple('x'+str(i)for i in range(9)));X=C.gens()
 R=[]
 for h in range(3):
   a,b=(h+1)%3,(h+2)%3;n=8
   path=Path(f'FMM-A1634-exact-double-L-two-pivot-transport-h{h}-start2-n89.json')
   raw=path.read_bytes();data=json.loads(raw)
   assert [z['t']for z in data]==list(range(2,91))
   M=[Mat([[int(H.get(tuple((idx if r==h else i if r==a else j)for r in range(3)),0))for j in range(n)]for i in range(n)])for idx in range(9)]
   def con(f):return sum((a*m for a,m in zip(f,M)),Mat(n,n))
   verified=0;total_poly=0;total_polar=0;hist=co.Counter()
   for D in data:
     f=[D['t']**k for k in range(9)];assert D['f']==f and D['axes']==[h,a,b]
     N=con(f);assert N.det()==Q(D['refdet'])
     Z=[N.transpose().solve(m.transpose()).transpose()for m in M]
     u,v=D['u'],D['v']
     A,B=[sum((q*m for q,m in zip(x,Z)),Mat(n,n))for x in (u,v)]
     rs,cs=D['rs'],D['cs']
     cut=lambda T:Mat([[T[i,j]for j in cs]for i in rs])
     assert cut(A*B-B*A).det()==Q(D['det6']) and cut(A*B-B*A).det()
     PL=[]
     for U,forms,y in zip((A,B),D['certificates'],(v,u)):
       W=[cut(U*m-m*U)for m in Z]
       z=pdet([[sum(m[i,j]*x for m,x in zip(W,X))for j in range(6)]for i in range(6)],C)
       L=[list(map(Q,G['form']))for G in forms]
       assert len(L)==6 and all(any(l)for l in L) and all(Mat([l,l0]).rank()==2 for l,l0 in it.combinations(L,2))
       scale=sum(v0*a for v0,a in zip(L[0],y));assert scale
       for l in L[1:]:
          p0=sum(v0*a for v0,a in zip(l,y));assert p0;scale*=p0
       scale=cut(A*B-B*A).det()/scale
       q=C.constant(scale)
       for l in L:q*=sum(a*x for a,x in zip(l,X))
       assert z==q;total_poly+=1
       G=[]
       for i,r in enumerate(forms):
          r0=[];r1=[]
          for sy in r['samples']:
             sy=list(map(Q,sy))
             assert sum(sum(a*b for a,b in zip(l,sy))==0 for l in L)==1
             assert sum(a*b for a,b in zip(L[i],sy))==0
             A0=sum((a*m for a,m in zip(sy,W)),Mat(6,6))
             w,v0=polars(A0)
             r0.append(w);r1.append(v0);total_polar+=1
          assert r0
          G.append((r0,r1))
       P=[]
       for I in it.combinations(range(6),3):
           R0=[r for j in I for r in G[j][0]]
           R1=[r for j in range(6)if j not in I for r in G[j][1]]
           r,s=Mat(R0).rank(),Mat(R1).rank()
           if r>3 or s>3:continue
           assert r==s==3
           P.append((R0,R1))
       PL.append(P)
     assert list(map(len,PL))==D['groups']
     for (R0,R1),(S0,S1) in it.product(*PL):
        dr,dc=Mat(R0+S0).rank(),Mat(R1+S1).rank()
        assert dr<6 or dc<6
        hist[dr,dc]+=1
     verified+=1
   print(h,'verified',verified,'polynomials',total_poly,'adjugate polars',total_polar,'hist',dict(hist),flush=True)
   R.append(dict(axis=h,distinct_references=verified,exact_polynomials=total_poly,exact_polar_pairs=total_polar,
                 incompatibilities=[[list(k),v]for k,v in sorted(hist.items())],sha256=hashlib.sha256(raw).hexdigest()))
 with Path('FMM-A1635-independent-double-L-transport-replay.json').open('x')as file:json.dump(dict(native_lost_slots=lost,axis_results=R),file,indent=2)
if __name__=='__main__':main()
