"""Complete rational rank-two pivot channels with any number of prescribed receiver cancellations."""
from sympy import symbols,Poly,QQ
from flint import fmpq_mat,fmpq
from itertools import combinations
from F98_exceptional_receiver_cancel import zero,E
from F40_cross_group_rank_substitution import cols,rows,ys,null,try_column,sha

def solve(P,b):
 # P_i are N_y×N_x, constraints y^T P_i x = b_i; both latent sizes ≤2.
 a=P[0].ncols();d=P[0].nrows();u=len(P);assert 0<a<=2 and 0<d<=2
 c=fmpq_mat([[x]for x in b]);assert u>0 and any(b);X=E(a);T=[];x0=symbols('q')
 def sync(p):return fmpq_mat([(M*p).entries()for M in P])
 def decode(A,z):
    g=try_column(A,c)
    if g is None:return None
    u=fmpq_mat(d,1)
    for i,r in g:u[i,0]=r
    assert A*u==c
    return z,u
 # Full column rank 2 locus: c must make every augmented 3×3 minor zero.
 if d==2:
    if a==1:
       y=decode(sync(X),X)
       if y is not None:return y
    else:
       F=[sync(cols(X,[0])),sync(cols(X,[1]))];Q=[]
       for J in combinations(range(u),3):
          def det(p):
              U=rows(F[0]+p*F[1],J);d=rows(c,J);return fmpq_mat([x+y for x,y in zip(U.tolist(),d.tolist(),strict=True)]).det()
          f0,fp,fm=[det(i)for i in [0,1,-1]];fc=(fp+fm)/2-f0;fb=(fp-fm)/2
          if any([f0,fb,fc]):Q.append(Poly(QQ(str(f0))+QQ(str(fb))*x0+QQ(str(fc))*x0*x0,x0,domain=QQ))
       cand=[cols(X,[1])]  # point at infinity
       if not Q:cand.extend([cols(X,[0]),cols(X,[0])+cols(X,[1])]);
       else:
          A=Q[0]
          for B in Q[1:]:A=A.gcd(B)
          cand += [fmpq_mat([[1],[str(-g.nth(0)/g.nth(1))]]) for g,m in A.factor_list()[1]if g.degree()==1]
       for x in cand:
          A0=sync(x)
          if A0.rank()==2:
            y=decode(A0,x)
            if y is not None:return y
 # Rank at most one: all columns proportional to c. Their augmented 2×2 minors are linear in x.
 u0=next(i for i,v in enumerate(b)if v);S=[]
 for i in range(u):
    for j in range(d):S.append([(b[u0]*P[i][j,k]-b[i]*P[u0][j,k])for k in range(a)])
 V=null(fmpq_mat(S))
 for j in range(V.ncols()):
    z=cols(V,[j]);y=decode(sync(z),z)
    if y is not None:return y
 return None

def main():
 H=E(2);A=fmpq_mat([['-5/4',0],[0,'-5/8']]);B=fmpq_mat([[0,-1],[-1,0]]);p=solve([H,A,B],[1,-1,-1]);assert p is not None; x,y=p;assert [(y.transpose()*T*x)[0,0]for T in [H,A,B]]==[1,-1,-1];print('positive finite pencil',sha(x),sha(y),flush=True)
 # If all columns of the three conditions live in one fixed contradictory assignment, exact answer is empty.
 assert solve([H,2*H,B],[1,-1,-1])is None
 # Rational rank-one compatible exceptional direction.
 x,y=solve([H,-H,(-1)*H],[1,-1,-1]);assert (y.transpose()*H*x)[0,0]==1;print('positive rank-one-compatible constraints',sha(x),sha(y),flush=True)
if __name__=='__main__':main()
