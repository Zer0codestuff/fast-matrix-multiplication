"""Extract spectral constraints on every rank-nine representation of width-ten core."""
import collections as co,itertools as it,json
from pathlib import Path
import sympy as s
def vec(u):
    i=next(v for v in u if v)
    return tuple(str(j/i)for j in u)
def get():
    H=next(E for E in json.loads(Path('FMM-A1320-one-plus-core-flattten-bounds.json').read_text())if E['index']==59)
    for h in range(3):
        a,b=(h+1)%3,(h+2)%3
        M=[s.zeros(7)for _ in range(7)]
        for t,c in H['compact_tensor']:M[t[h]][t[a],t[b]]=s.Rational(c)
        T=next(T for z in range(1,10) if (T:=sum((z**i*A for i,A in enumerate(M)),s.zeros(7))).det())
        Y=[A*T.inv()for A in M]; Z=[A*B-B*A for A,B in it.combinations(Y,2)]
        K=s.Matrix.hstack(*s.Matrix.vstack(*Z).nullspace())
        Ls=s.Matrix.hstack(*s.Matrix.hstack(*Z).T.nullspace())
        assert K.cols==Ls.cols==3
        def flags(C,Y,right):
            X=[C.gauss_jordan_solve(A*C)[0]for A in Y]
            a0=next(A for k in range(1,10) if len((A:=sum((k**i*R for i,R in enumerate(X)),s.zeros(3))).eigenvals())==3)
            R=[]
            for _,_,vs in a0.eigenvects():
                assert len(vs)==1
                u=C*vs[0];j=next(i for i,v in enumerate(u)if v)
                char=tuple((A*u)[j]/u[j] for A in Y)
                assert all(A*u==c*u for A,c in zip(Y,char))
                vv=T.T*u if right else u
                R.append((vec(char),vec(vv),str(char)))
            return R
        yield h,flags(K,Y,False),flags(Ls,[A.T for A in Y],True)
def main():
    H=list(get())
    for h,L,R in H:
        print('axis',h)
        for tag,V in [('L',L),('R',R)]:
            for x,y,z in V:
                print(tag,str([(i,a)for i,a in enumerate(x)if a!='0']),str([(i,a)for i,a in enumerate(y)if a!='0']))
    with Path('FMM-A1332-width10-forced-spectral-flags-result.json').open('x')as file:json.dump(H,file,indent=2);file.write('\n')
if __name__=='__main__':main()
