"""One-mean-term weighted crown degeneration: rational coefficient identity."""
from pathlib import Path
import sympy as s
import json,time,sys

def main():
    H=json.loads(Path('B-E35-CROWN-ORBIT-RESIDUAL-RANK1-ll-pp.json').read_bytes());l,p,h,k,t=s.symbols('l p h k t');a=l+p;N=l*l+l*p-4*l-3*p
    K=s.sympify(H['elimination']['k'])
    Q=h*h+(3*l+2*p-6)*h+2*l*l+3*l*p-8*l+p*p-6*p+9
    A,B,C,D=[s.factor(s.sympify(v).subs(k,K))for v in H['binary_coefficients']]
    assert s.cancel(A*C-B*B)==0
    W=s.factor(D-B**3/A**2)
    assert s.cancel(W-l**3*p*Q/(a*(h+l+p-3)*N))==0
    lam=a-1
    Poly=t**3-h*t*t+K*t-(lam+h-K)/lam
    Nt=lam*t*t-(lam*h+1)*t+h+lam*K-1
    assert s.cancel(s.resultant(Poly,Nt,t)-a**3*Q/N)==0
    F0=s.QQ.frac_field(l,p,t)
    V0=s.Poly(Poly-(t*t+(a-2)*t+1)*(t-h-a+2),h,domain=F0)
    assert V0.rem(s.Poly(Q,h,domain=F0)).is_zero
    Q0=s.Poly(Q,h)
    assert s.cancel(Q0.discriminant()-l*(l-4))==0
    print('exact one-term residual',W,flush=True)
    U=[]
    for ll,pp in ((4,1),(4,12),(5,1),(6,2),(7,1),(8,1),(9,1),(9,2),(9,5),(12,1)):
        sub={l:ll,p:pp};hits=[]
        for sig in (-1,1):
            d=ll*(ll-4)
            h0=(-(3*ll+2*pp-6)+sig*s.sqrt(d))/2;k0=s.radsimp(K.subs(sub|{h:h0}))
            F=s.QQ.algebraic_field(s.sqrt(d))if not s.sqrt(d).is_rational else s.QQ
            lam=ll-1+pp;P=s.Poly(t**3-h0*t*t+k0*t-(lam+h0-k0)/lam,t,domain=F)
            D0=s.radsimp(P.discriminant())
            # At the boundary the weights may have poles, but neighboring
            # parameters are valid by the generic saturation checks.
            assert h0+ll+pp-3!=0 and N.subs(sub)!=0
            E=dict(sign=sig,h0=str(h0),k0=str(k0),P=str(P.as_expr()),Discr=str(D0),Discr_float=float(D0),real_locus=bool(D0>0),limit_denominator=str(s.simplify((h+l+p-3).subs(sub|{h:h0}))))
            hits.append(E)
        u=dict(l=ll,p=pp,complex_border_upper=3*ll+1,real_border_upper=3*ll+1 if any(X['real_locus']for X in hits) else None,boundary=hits)
        U.append(u);print(ll,pp,[(v['Discr_float'],v['real_locus'])for v in hits],flush=True)
    Path('B-E35-CROWN-WEIGHTED-BORDER3l-PLUS1.json').write_text(json.dumps(dict(k=str(K),Q=str(Q),mean_weight=str(A),mean_slope=str(s.factor(B/A)),error=str(W),boundary_slope_factorization='(t^2+(l+p-2)*t+1)*(t-h-l-p+2)',N_resultant='(l+p)^3 Q / (l^2+l*p-4*l-3*p)',uniform_real_l_min=4,charts=U),indent=2)+chr(10))
if __name__=='__main__':main()
