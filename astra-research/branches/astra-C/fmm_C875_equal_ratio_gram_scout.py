"""Exact scalar-Q Gram compatibility for C873/874. No files outside the branch."""
from sympy import symbols, Rational as Q, Matrix, factor, Poly, cancel, together
import argparse, itertools
n,m,c,e,d = symbols('n m c e d', real=True)
R=Matrix([[-Q(1,2),-Q(3,2)],[Q(1,2),-Q(1,2)]])
J=Matrix([[-Q(1,8),-Q(1,8)],[Q(1,8),-Q(1,24)]])
Ci=J.inv()
ak=Matrix([-6,-6])
def build(phase, sr, ss):
    B=(n*n+3)/12/(n+1)
    D=(m*m+3)/12/(m+1)
    r=Matrix([B,c])
    st=Matrix([D,e])
    RR=R**phase
    al=RR.T*Matrix([-6,6])
    s=RR.inv()*st
    b=-Ci.T*r
    a=-Ci*s
    fr=n*(c+sr*(B+Q(1,2))/3)
    gr=(n-12*B)*(c-sr*(B+Q(1,2))/3)
    gs=m*(-e+ss*(D+Q(1,2))/3)
    fs=(m-12*D)*(-e-ss*(D+Q(1,2))/3)
    rr=fr+gr+Q(1,2)-2*B**2-6*c**2
    s2=fs+gs+Q(1,2)-2*D**2-6*e**2
    rs=Q(1,2)+gs+fr+(b.T*J*a)[0]
    rk=Matrix([[n+(r.T*ak)[0],m+(r.T*al)[0]]])
    sk=Matrix([[n+(ak.T*s)[0],m+(al.T*s)[0]]])
    gkl={0:6*(1-2*d)/(d+1),2:6*(d-2)/(d+1)}[phase]
    S=Matrix([[-6,gkl],[gkl,-6]])
    Si=S.inv()
    rho=rr-(rk*Si*rk.T)[0]
    sigma=s2-(sk*Si*sk.T)[0]
    eta=rs-(rk*Si*sk.T)[0]
    vp=Matrix([rho-eta,sigma-eta])
    return vp,rho,(rk,sk,rr,s2,rs)
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--phase',type=int,choices=(0,2),default=0)
    ap.add_argument('--signs',type=int,nargs=2,default=(1,1))
    st=ap.parse_args()
    vp,rho,others=build(st.phase,*st.signs)
    print("phase",st.phase,"signs",st.signs)
    for h in list(vp)+[rho]:
        pq=Poly(together(h).as_numer_denom()[0],c,e)
        print("degree",pq.total_degree())
        for mon,u in pq.terms():
            print(mon, factor(u))
