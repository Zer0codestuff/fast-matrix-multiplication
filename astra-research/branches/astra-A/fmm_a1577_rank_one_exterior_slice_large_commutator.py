"""Reconstruct the projected 9×10×10 tensor for the rank-one exterior slice branch."""
import itertools as it,json,random
import sympy as sp
from pathlib import Path
from fmm_a1527_exact_completion_coordinates import exact

def main():
 H=exact();H.pop((9,9,9));L=sp.eye(9)[:,8];rr=random.Random(741586)
 E=sp.eye(10);s=E[:,9];K=E[:,8];I=E[:,:9]
 R=[]
 for h in range(3):
    axes=[h,(h+1)%3,(h+2)%3]
    M=[sp.Matrix(10,10,lambda i,j:H.get(tuple((k,i,j)[axes.index(a)]for a in range(3)),0))for k in range(9)]+[sp.zeros(10)]
    for j in range(3):
        av,bv,v=[sp.Matrix([rr.randint(-2,2)for _ in range(9)])for _ in range(3)]
        da,db,dc=(2,-1,3)if j%2==0 else (1,0,-2)
        assert sp.Matrix.hstack(L,av,v).rank()==3
        # Build original, then project A; do not use the already transformed formula.
        Cfull=[M0.copy()for M0 in M]
        def add(a,b,c):
            for i,z in enumerate(a):
                if z:Cfull[i]+=z*b*c.T
        add(s,s,s);add(I*av+da*s,s,K);add(K,I*bv+db*s,s);add(s,K,da*dc*K+dc*s)
        P=sp.eye(10);P[8,9]=-dc
        Q=sp.eye(10);Q[8,9]=-da
        AA=[P*(Cfull[i]-v[i]*Cfull[9])*Q.T for i in range(9)]
        D=[M[i][:9,:9]+db*da*dc*L[i]*(L*L.T)-dc*av[i]*(L*L.T)-da*L[i]*(bv*L.T)for i in range(9)]
        for i in range(9):
            V=sp.zeros(10);V[:9,:9]=D[i];V[:9,9]=L[i]*(bv-db*dc*L);V[9,:9]=(av-da*db*L)[i]*L.T
            V[9,9]=db*L[i]-v[i]
            assert AA[i]==V,(h,j,i,AA[i]-V)
        W=sp.Matrix.hstack(*sp.Matrix.hstack(L,av).T.nullspace())
        got=None
        def con(w):return sum((z*m for z,m in zip(w,AA)),sp.zeros(10))
        for tr in range(60):
            f,y,z=[W*sp.Matrix([rr.randint(-2,2)for _ in range(7)]) for _ in range(3)]
            x=sp.Matrix([rr.randint(-2,2)for _ in range(8)]+[1])
            N=con(f)
            if not N.det():continue
            G=N.inv();Y=con(y)*G;Z=con(z)*G;X=con(x)*G
            if (Z*Y-Y*Z)[:9,:9].rank()!=6:continue
            for t in (1,2,3):
                A=X+t*Z;D0=A*Y-Y*A
                rank=D0[:9,:9].rank()
                if rank>=7:
                    got=dict(axis=h,trial=j,reference=list(map(str,f)),y=list(map(str,y)),z=list(map(str,z)),x=list(map(str,x)),
                             t=t,rank=rank,full_rank=D0.rank(),reference_det=str(N.det()),a=list(map(str,av)),b=list(map(str,bv)),
                             ratio=list(map(str,v)),delta=[da,db,dc]);break
            if got:break
        assert got
        R.append(got);print(h,j,got['rank'],got['full_rank'],flush=True)
 with Path('FMM-A1577-rank-one-exterior-commutator-replay-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
