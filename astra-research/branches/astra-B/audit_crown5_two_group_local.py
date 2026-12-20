"""Non-equivariant 2+3 block mean-pencil obstruction or constructive rank15 scout."""
from pathlib import Path
from itertools import product,combinations
import sympy as s
import json,time,sys

def main():
    h,k,t=s.symbols('h k t')
    U=s.QQ.frac_field(h,k)
    def f(x):return s.Poly(x,t,domain=U)
    g=f(t**3-h*t*t+k*t-(4+h-k)/4)
    n=f(-1+h-t+4*(k-h*t+t*t));iv=s.invert(n,g)
    # coordinates x,y,c with group cross sums (x+y)/2±c.
    A=(1,3,-2);B=(1,3,2);m=(0,-1,0)
    W=[(f(B[i]-(h-t)*m[i]+(k-h*t+t*t)*A[i])*iv)%g for i in range(3)]
    def total(q):
        return 2*int(q==(0,0,0))+6*int(q==(1,1,1))+6*s.prod(s.Rational((1,1,2)[j],2)for j in q)+6*s.prod(s.Rational((1,1,-2)[j],2)for j in q)
    T=[]
    for i in range(3):
        M=[]
        for j in range(3):
            M.append([s.factor(total((i,j,k0))-3*(((W[i]*W[j]*W[k0])*n)%g).nth(2))for k0 in range(3)])
        T.append(s.Matrix(M))
    den=s.lcm([s.denom(w)for M in T for w in M]);D=[M.applyfunc(lambda q:s.cancel(den*q))for M in T]
    print('denom',s.factor(den),flush=True)
    F=[]
    for i,j,k0 in ((0,1,2),(1,0,2),(2,0,1)):
        P=D[j]*D[i].adjugate()*D[k0]-D[k0]*D[i].adjugate()*D[j]
        for a,b in combinations(range(3),2):
            q=s.factor(P[a,b])
            if q:F.append(q)
    print('commutators',list(map(str,F)),flush=True)
    Q=[s.Poly(w,h,k)for w in F]
    if Q:
        z=s.gcd_list(F);print('gcd',s.factor(z),flush=True)
        Q=[s.cancel(v/z)for v in F]
        G=s.groebner(Q,h,k,domain=s.QQ)
    else:z=0;G=[]
    print('remaining ideals',G,flush=True)
    J=dict(denom=str(s.factor(den)),scaled_matrices=[str(M)for M in D],commutator_nonzero=list(map(str,F)),common_scale=str(z),factor_gcd=str(s.factor(z)),groebner=list(map(str,G)))
    Path('B-E35-CROWN5-TWO-GROUP-LOCAL-ANALYSIS.json').write_text(json.dumps(J,indent=2)+'\n')
if __name__=='__main__':main()
