"""Exact uniform mean constraints and no independent local-palette mixing."""
from pathlib import Path
import sympy as s
import json

def run():
    t,l,h,k,K=s.symbols('t l h k K');L=l-1
    U=s.QQ.frac_field(l,h,k)
    def f(x):return s.Poly(x,t,domain=U)
    P=f(t**3-h*t*t+k*t-(L+h-k)/L)
    n=f(-1+h-t+L*(k-h*t+t*t));iv=s.invert(n,P)
    A=n+2*l+l*l*iv
    q0=s.factor(A.nth(2));q1=s.factor((A*f(t)%P).nth(2))
    E=s.factor((n+3*l+3*l*l*iv+l**3*(iv*iv%P)).nth(2)-L)
    den=(l-2)*h+k+l*l-4*l+3
    assert s.cancel(q0-L*(1+l/den))==0
    assert s.cancel(q1-((l*l-2*l+2)*h-k+l**3-4*l*l+6*l-3)/den)==0
    u=h+l-1
    R=s.factor(s.numer(E))
    assert s.cancel(E.subs(k,u+L*u*u/(l-4)))==0
    k0=s.solve(s.Eq(q0,s.symbols('a')),k)[0];b=s.factor(q1.subs(k,k0))
    assert s.diff(b,h)!=0
    r=2*l*(l-(l-4)*K)/((l-4)*K*K+3*l);Y=l+K*r
    z=r-L;x=(L*z+1)/(l-4);u0=s.cancel(z*(z-1+Y)/(2*x))
    hh=u0-L;kk=u0+L*u0*u0/(l-4)
    assert s.cancel(P.as_expr().subs({h:hh,k:kk,t:z},simultaneous=True))==0
    assert s.cancel(s.diff(z,K).subs(K,0)+2*(l-4)/3)==0
    for i in range(4):
        assert s.factor(((n*f(t)**i)%P).nth(2))==(L,-1,-1,L)[i]
    for i in range(3):
        assert s.factor((((n+l)*f(t)**i)%P).nth(2))==(L,-1,L)[i]
    a0,b0,c0,d0=s.symbols('a0 b0 c0 d0')
    W=s.ones(3);X=s.diag(a0,0,0)+d0*W;Y0=s.diag(0,b0,0)+d0*W;Z=s.diag(0,0,c0)+d0*W
    C=(Y0*X.adjugate()*Z-Z*X.adjugate()*Y0).applyfunc(s.factor);assert C[1,2]==-a0*b0*c0*d0
    J=dict(commutator_entry=str(C[1,2]),moment_q0=str(q0),moment_q1=str(q1),pure_mean_residual=str(E),q0_equals_a_implies_k=str(k0),q1_after_q0=str(b),derivative_at_sample=str(s.factor(s.diff(z,K).subs(K,0))),family_sum=str(s.factor(hh)),family_pair_sum=str(s.factor(kk)))
    Path('B-E35-CROWN-UNWEIGHTED-MOMENT-COMPATIBILITY.json').write_text(json.dumps(J,indent=2)+'\n');print(J,flush=True)
if __name__=='__main__':run()
