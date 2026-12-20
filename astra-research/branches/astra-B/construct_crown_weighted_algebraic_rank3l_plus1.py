"""Rank 3l+1 over algebraic extensions, and real when the slope cubic splits."""
from pathlib import Path
import sympy as s
import json,time,sys
def run(l,p):
    J=json.loads(Path('B-E35-CROWN-ORBIT-RESIDUAL-RANK1-ll-pp.json').read_bytes());L,pp,h,k,t=s.symbols('l p h k t');sub={L:l,pp:p}
    K=s.factor(s.sympify(J['elimination']['k']).subs(sub));lam=l-1+p;d=l*(l-4);O=[]
    for sg in (-1,1):
        H=(-(3*l+2*p-6)+sg*s.sqrt(d))/2;k0=s.radsimp(K.subs(h,H))
        poly=t**3-H*t*t+k0*t-(lam+H-k0)/lam
        F=s.QQ.algebraic_field(s.sqrt(d)) if s.sqrt(d).is_rational is False else s.QQ
        P=s.Poly(poly,t,domain=F);D=s.simplify(P.discriminant());assert D!=0
        N=s.Poly(lam*t*t-(lam*H+1)*t+H+lam*k0-1,t,domain=F);assert P.gcd(N).degree()==0
        Q0=s.Poly(k0-H*t+t*t,t,domain=F)
        A=N+l;B=N+(p+l)-p*Q0
        Z=N.invert(P);W=(Z*Z)%P
        def term(i):
            M=((A**(3-i)*B**i)%P*W)%P;v=M.nth(2)
            return s.radsimp(l*(l-1)+(l*p if i in (0,3)else 0)-l*v)
        S=[term(i)for i in range(4)]
        assert all(s.simplify(v)==0 for v in (S[1]*S[3]-S[2]*S[2],S[1]*S[2]-S[0]*S[3],S[0]*S[2]-S[1]*S[1]))
        W0=s.radsimp(S[0]);alpha=s.radsimp(S[1]/S[0])
        assert all(s.simplify(S[i]-W0*alpha**i)==0 for i in range(4))
        X=s.Poly(t,t,domain=F)
        # Homogeneous Lagrange identities for centered and one-mean parts.
        for i in range(4):assert ((N*X**i)%P).nth(2)==(lam,-1,-1,lam)[i]
        for i in range(3):
            assert ((A*X**i)%P).nth(2)==(lam,-1,l-1)[i]
            assert ((B*X**i)%P).nth(2)==(l-1,-1,lam)[i]
        real=bool(D>0)
        E=dict(l=l,p=p,sign=sg,h=str(H),k=str(k0),slope_polynomial=str(P.as_expr()),discriminant=str(D),signed_discriminant=float(D),real=real,upper=3*l+1,binary_weight=str(W0),binary_slope=str(alpha),residual_coeff=list(map(str,S)),adjusted_shifts=[str(A.as_expr()),str(B.as_expr())])
        O.append(E);print(l,p,sg,'D=',float(D),'real',real,'binary',W0,alpha,flush=True)
    return O
if __name__=='__main__':
    O=[]
    for l,p in [(9,1),(9,2),(9,5),(12,1),(5,1),(6,2),(7,1),(8,1)]:
        O.extend(run(l,p))
        Path('B-E35-CROWN-WEIGHTED-ALGEBRAIC-RANK3l-PLUS1.json').write_text(json.dumps(O,indent=2)+chr(10))
