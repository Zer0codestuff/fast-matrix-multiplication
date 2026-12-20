"""Interior wedge restrictions from repeated-projection labels in a tight rank chart."""
from pathlib import Path
from itertools import product,combinations
import sympy as s
import json,time,sys

def wedge_kernel(l,a,b,Pa):
    K=[[-l,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
       [0,0,0,0,0,0,0,0,0,0,l,1,0,0,1,0,0,0,0,0],
       [-l,l-1,l,0,-1,0,0,-1,0,0,-l,0,1,0,0,1,0,0,0,0],
       [l*l,-l*(l-2),-l*(l-1),0,l,0,0,l-1,0,0,0,-l,-l,0,0,0,0,1,0,0]]
    def sign(q):return (-1)**sum(x>y for i,x in enumerate(q)for y in q[i+1:])
    P=list(combinations(range(5),2));Q=list(combinations(range(5),3));J={v:i for i,v in enumerate(Q)};U=[]
    for K0 in K:
        R=[s.S(0)]*10
        for i,(u,v)in enumerate(P):
            z=a*K0[i]+b*K0[i+10]
            if not z:continue
            for j in range(len(Pa)):
                if j==u or j==v:continue
                q=(u,v,j);R[J[tuple(sorted(q))]]+=sign(q)*Pa[j]*z
        U.append([s.factor(v)for v in R])
    return s.Matrix(U)

def block_analysis(l):
    a,b=s.symbols('a b');M=wedge_kernel(l,a,b,(0,0,0,0,1))
    # Over arbitrary coefficient d_A,d_B not both zero, image against e5
    # already rank at least three, established by checking the two coordinate
    # types and factorization of generic minors with saturation a b.
    G=[]
    for r in combinations(range(4),3):
        for c in combinations(range(10),3):
            f=s.factor(M[list(r),list(c)].det())
            if f:G.append(f)
    return dict(generic_gcd=str(s.factor(s.gcd_list(G))),only_a_rank=M.subs({a:1,b:0}).rank(),only_b_rank=M.subs({a:0,b:1}).rank())

def analyze(l,bound):
    x,y,m,z=s.symbols('x y m z');N=wedge_kernel(l,x,y,(x,y,m-s.Rational(1,l)*x,m-s.Rational(1,l)*y))
    cols=[j for j in range(10)if any(N[:,j])];M=N[:,cols]
    k=bound+1;S=[]
    for r in combinations(range(4),k):
        for c in combinations(range(len(cols)),k):
            q=s.factor(M[list(r),list(c)].det())
            if q and not any(s.cancel(q/z0).is_constant()for z0 in S):S.append(q)
    Q0=[s.groebner([a.subs(u,1)for a in S],x,y,m,domain=s.QQ,order='grevlex')for u in (x,y)]
    print(l,bound,'matrix',M,'closed', [list(map(str,Q))for Q in Q0],flush=True)
    return dict(l=l,bound=bound,restricted_wedge=str(M),generator_minors=list(map(str,S)),x_nonzero_groebner=list(map(str,Q0[0])),y_nonzero_groebner=list(map(str,Q0[1])))
def main():
    l=s.symbols('l');D=block_analysis(l);print(D,flush=True)
    O=[analyze(l,s0)for l,s0 in ((10,1),(11,2),(13,1),(14,2),(16,1),(17,2))]
    Path('B-E35-CROWN-NEAR-SATURATION-LOCAL-RANK.json').write_text(json.dumps(dict(generic=D,cases=O),indent=2)+chr(10))
if __name__=='__main__':main()
