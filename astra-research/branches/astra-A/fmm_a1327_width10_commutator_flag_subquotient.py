"""Flag obstruction: hypothetical rank nine forces each visible four-dimensional module to rank <=6."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,json
import sympy as sp
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul
from fmm_a1238_portal_parallel_exact_rebase import dependencies
def sub(U,Y):
    S=sp.Matrix.hstack(*U)
    p=list(S.T.rref()[1]); inv=S.extract(p,list(range(len(U)))).inv()
    Z=[]
    for V in Y:
        B=inv*(V*S).extract(p,list(range(len(U))))
        assert V*S==S*B
        Z.append(B)
    return Z
def quo(U,Y):
    I=list(U)
    for i in range(Y[0].rows):
        e=sp.eye(Y[0].rows)[:,i]
        if sp.Matrix.hstack(*I,e).rank()>len(I):I.append(e)
    G=sp.Matrix.hstack(*I);Q=G.inv();Z=[]
    for V in Y:
        M=Q*V*G
        assert M[len(U):,:len(U)]==sp.zeros(Y[0].rows-len(U),len(U))
        Z.append(M[len(U):,len(U):])
    return Z
def main():
    H=next(E for E in json.loads(Path('FMM-A1320-one-plus-core-flattten-bounds.json').read_text())if E['index']==59)
    X={tuple(k):Q(v)for k,v in H['compact_tensor']};R=[]
    for h in range(3):
      a,b=(h+1)%3,(h+2)%3
      M=[sp.zeros(7)for _ in range(7)]
      for t,c in X.items():M[t[h]][t[a],t[b]]=sp.Rational(c)
      V=None
      for z in range(1,10):
        T=sum((z**i*A for i,A in enumerate(M)),sp.zeros(7))
        if T.det():V=T;break
      assert V is not None
      Y=[A*V.inv()for A in M]
      C=[A*B-B*A for A,B in it.combinations(Y,2)]
      U=sp.Matrix.hstack(*C).columnspace();W=sp.Matrix.vstack(*C).nullspace()
      assert len(U)==4 and len(W)==3
      qL=quo(U,Y);sK=sub(W,Y)
      assert all(B*C==C*B for B,C in it.combinations(qL,2))and all(B*C==C*B for B,C in it.combinations(sK,2))
      Z=sp.Matrix.hstack(*U);D=sp.Matrix.hstack(*W)
      rr=[]
      for i,j in it.combinations(range(7),2):
        N=Y[i]*Y[j]-Y[j]*Y[i]
        if N.rank()==4:rr=[i,j];break
      if not rr:
        for i,j in it.product(range(1,6),repeat=2):
            A=sum((i**k*A for k,A in enumerate(Y)),sp.zeros(7));B=sum((j**(6-k)*A for k,A in enumerate(Y)),sp.zeros(7))
            if (A*B-B*A).rank()==4:rr=[i,j,'combined'];break
      assert rr
      blocks=[]
      for name,F in [('restriction',sub(U,Y)),('quotient',quo(W,Y))]:
        Q0={(i,j,k):Q(A[j,k])for i,A in enumerate(F)for j,k in it.product(range(4),repeat=2)if A[j,k]}
        Q1,D=compact(Q0);r,l=commutator(Q1,D,7);B=[]
        for u in range(3):
            for p in (1,2,3):
                if p>=D[u]:continue
                q,m=koszul(Q1,D,u,p);B.append([u,p,q,m]);r=max(r,q)
        mm=sp.Matrix([ [F[i][j,k]for j,k in it.product(range(4),repeat=2)]for i in range(7)])
        print(h,name,'shape',D,'ranklower',r,'basis slices',mm.T.rref()[1], 'comm',l,'Koszul',B,flush=True)
        blocks.append(dict(name=name,shape=D,block=[[list(t),str(v)]for t,v in Q0.items()],compact=[[list(t),str(v)]for t,v in Q1.items()],
                            rank_lower=r,Koszul=B))
      R.append(dict(mode=h,reference=[z**i for i in range(7)],rank4_comm=rr,blocks=blocks))
    with Path('FMM-A1327-width10-commutator-flag-subquotient-result.json').open('x')as file:json.dump(R,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
