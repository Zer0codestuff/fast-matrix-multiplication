"""Exact Steinberg/Strassen commutator ideal for remaining A1517 two-variable frames."""
import collections as co
import itertools as it,json,random
from pathlib import Path
import sympy as sp
from fmm_a1445_exact_finite_flip_breakpoints import read

def v(u):
    return sp.SparseMatrix(36,1,{(i,0):x for i,x in u.items()})

def linear(M,seed):
    return sum(((((i+19)*(seed+31))**3+1471*i**2*seed+11*seed)%97-40)*A for i,A in enumerate(M))

def main():
    H,S=read('FMM-A1457-full-r153-core-variant-0.json');T=[[v(u)for u in f]for f in S[-21:]]
    G=json.loads(Path('FMM-A1470-local-multiplus-closure-and-seed-contacts-result.json').read_text())['packets']
    cert=json.loads(Path('FMM-A1518-native-bridge-forced-rays-result.json').read_text())
    e={j:next((h for h in range(3)if sp.Matrix.hstack(*(T[i][h]for i in g)).rank()==1),None)for j,g in enumerate(G)if len(g)>1}
    K=[]
    for z,B in enumerate(cert):
        assert B['ok'];F=[];var=[]
        for j,n in B['parts']:
            I=G[j]
            if n==len(I):F.extend(T[i]for i in I);continue
            R=B['axes'][str(j)];assert len(I)==2 and sum(x is None for x in R)<=2
            h=e[j];a,b=(h+1)%3,(h+2)%3
            f=T[I[0]][h];g=T[I[1]][h];k=next(k for k,u in enumerate(f)if u);l=g[k]/f[k]
            U={}
            for r in (a,b):
                if R[r]is not None:U[r]=sp.Matrix(list(map(sp.Rational,R[r])))
            if len(U)==2:
                p=U[a][0]*U[b][0]+U[a][1]*U[b][1]/l;assert p
                U[b]/=p
            else:
                x,y=next(iter(U.items()));q=a+b-x
                p=sp.Matrix([y[0],y[1]/l]);k=next(k for k,c in enumerate(p)if c)
                t=sp.Symbol(f't{len(var)}');var.append(t)
                W=sp.zeros(2,1);W[k]=1/p[k];W+=t*sp.Matrix([-p[1],p[0]])
                assert sp.expand(p.dot(W))==1
                U[q]=W
            F0=[None]*3;F0[h]=f
            for r in (a,b):F0[r]=T[I[0]][r]*U[r][0]+T[I[1]][r]*U[r][1]
            F.append(F0)
        RNG=random.Random(38491+z);R=[];basis=None
        for sl in range(8):
            h=sl%3;a,b=(h+1)%3,(h+2)%3
            P=[sp.Matrix([[RNG.randrange(-3,4)for _ in range(36)]for _ in range(4)]) for _ in range(3)]
            V=[[P[i]*f for i,f in enumerate(g)]for g in F]
            L=[sum((f[h][i]*(f[a]*f[b].T)for f in V),sp.zeros(4)).applyfunc(sp.expand) for i in range(4)]
            M=sum((c*l for c,l in zip([1,2,-1,3],L)),sp.zeros(4))
            J=M.adjugate(method='berkowitz').applyfunc(sp.expand)
            for i,j in it.combinations(range(4),2):
                C=(L[i]*J*L[j]-L[j]*J*L[i]).applyfunc(sp.expand)
                for f in C:
                    if not f:continue
                    if not var or not f.free_symbols:
                        R=[sp.sympify(f)];basis=[1];break
                    g=sp.Poly(f,*var,domain=sp.QQ).monic().as_expr()
                    if g in R or (basis is not None and not basis.reduce(g)[1]):continue
                    R.append(g);basis=sp.groebner(R,*var,domain=sp.QQ)
                    if list(basis)==[1]:break
                if basis is not None and list(basis)==[1]:break
            if basis is not None and list(basis)==[1]:break
        row=dict(parts=B['parts'],vars=list(map(str,var)),eqs=list(map(str,R)),ideal=None if basis is None else list(map(str,basis)),excluded=basis is not None and list(basis)==[1])
        K.append(row)
        print(z,'vars',var,'eqs',len(R),'ideal',row['ideal'],flush=True)
    with Path('FMM-A1519-native-bridge-uniform-commuting-result.json').open('x')as file:json.dump(K,file,indent=2)
if __name__=='__main__':main()
