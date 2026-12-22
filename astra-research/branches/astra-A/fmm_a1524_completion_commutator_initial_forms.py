"""Initial equations at zero outer perturbation; exact rational Hessian constraints."""
import itertools as it, collections as co,json,random
from pathlib import Path
import sympy as sp
from fmm_a1521_masked_rank14_completion_search import setup

def main():
    _,V,_=setup();T={p:sp.Rational(V[p])for p in it.product(range(10),repeat=3)if V[p]};assert all(z.q==1 for z in T.values())
    P=sp.symbols('w:30');R=[]
    W=[tuple((i if g==h else 9 if g==(h+1)%3 else 8)for g in range(3))for h in range(3)for i in range(10)]
    for h in range(3):
        a,b=(h+1)%3,(h+2)%3
        M=[sp.zeros(10)for _ in range(10)]
        d=[sp.zeros(10)for _ in range(10)]
        for t,v in T.items():M[t[h]][t[a],t[b]]=v
        for t,v in zip(W,P):d[t[h]][t[a],t[b]]=v
        def yy(w,M):return sum((z*A for z,A in zip(w,M)),sp.zeros(10))
        rr=random.Random(63203+h)
        done=0
        for i in range(60):
            ref=[rr.randrange(-2,3)for _ in range(10)];U=yy(ref,M)
            if not U.det(method='domain-ge'):continue
            u=[rr.randrange(-2,3)for _ in range(10)];v=[rr.randrange(-2,3)for _ in range(10)]
            X,Y=yy(u,M),yy(v,M);J=U.inv()
            C=(X*J*Y-Y*J*X);r=C.rank()
            if r!=7:continue
            L=sp.Matrix.hstack(*C.T.nullspace()).T;N=sp.Matrix.hstack(*C.nullspace())
            du,du0,dv=yy(ref,d),yy(u,d),yy(v,d)
            derivative=L*(du0*J*Y+X*J*dv-X*J*du*J*Y-dv*J*X-Y*J*du0+Y*J*du*J*X)*N
            derivative=derivative.applyfunc(sp.expand)
            eqs=[]
            for a0,b0 in it.product(it.combinations(range(3),2),repeat=2):
                f=sp.Poly(derivative.extract(a0,b0).det(),*P,domain=sp.QQ)
                if f:eqs.append(str(f.monic().as_expr()))
            R.append(dict(axis=h,r=r,det=str(U.det()),ref=ref,u=u,v=v,matrix=[[str(g)for g in t]for t in derivative.tolist()],equations=eqs))
            done+=1
            if done>=5:break
        print(h,'done',done,flush=True)
    with Path('FMM-A1524-completion-commutator-tangent-equations-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
