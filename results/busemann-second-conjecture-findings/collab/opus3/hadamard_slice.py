"""Explicit Hadamard metric on R^3 in which the slice function
        Phi_m(z) = d(c,z) - d(c, R_m z)
is NOT increasing when z moves radially away from c, at a point with Phi_m(z)=0.

g = N(x,y)^2 dx^2 + |dy|^2,  y in R^2,  N = 1 + lam w^2 ( sqrt(1+<q(x),y>^2/w^2) - 1 ),
q(x) = (cos phi, sin phi), phi = om*x.  N>=1 is smooth and convex in y, the slices x=const are
flat and totally geodesic, and the only curvature is -Hess_y N / N, so K<=0.  Complete and simply
connected, hence a straight G-space with unique geodesics.  Distances by shooting (any solution of
the two-point problem is THE geodesic).  Run: uv run --with numpy --with scipy python hadamard_slice.py
"""
import numpy as np, sys
from scipy.integrate import solve_ivp
lam,om,w,Rc=[float(t) for t in sys.argv[1:5]] if len(sys.argv)>4 else (60.,np.pi/2,1e-3,10.)
def rhs(t,s):
    x,y1,y2,px,p1,p2=s; C,S=np.cos(om*x),np.sin(om*x); u=C*y1+S*y2; r=np.sqrt(1+(u/w)**2)
    N=1+lam*w*w*(r-1); dNu=lam*u/r; f=px*px/N**3
    return [px/N**2,p1,p2,f*dNu*om*(-S*y1+C*y2),f*dNu*C,f*dNu*S]
def Nf(p): u=np.cos(om*p[0])*p[1]+np.sin(om*p[0])*p[2]; return 1+lam*w*w*(np.sqrt(1+(u/w)**2)-1)
def exp(p,v):
    """v = initial covector; returns endpoint.  Length = sqrt(vx^2/N^2+|vy|^2)."""
    L=np.linalg.norm(v)
    s=solve_ivp(rhs,(0,1),np.concatenate([p,v]),method='DOP853',rtol=1e-12,atol=1e-14,max_step=min(1.,.02/max(L,1e-9)*max(1,L/2)))
    return s.y[:3,-1]
def length(p,v): return np.sqrt((v[0]/Nf(p))**2+v[1]**2+v[2]**2)
def log(p,q,v=None):
    p,q=np.array(p,float),np.array(q,float); v=(q-p) if v is None else v.copy()
    F=exp(p,v)-q
    for it in range(60):
        n=np.linalg.norm(F)
        if n<1e-12*(1+np.linalg.norm(q-p)): break
        h=1e-6*min(1,.1+np.linalg.norm(v)); J=np.column_stack([(exp(p,v+h*e)-exp(p,v-h*e))/(2*h) for e in np.eye(3)])
        dv=np.linalg.solve(J,F); a=1.
        while a>1e-4:
            G=exp(p,v-a*dv)-q
            if np.linalg.norm(G)<n: break
            a/=2
        v=v-a*dv; F=G
        if a<=1e-4: break
    return v,np.linalg.norm(F)
def dist(p,q,v=None): v,e=log(p,q,v); return length(np.array(p,float),v),v,e
def jac():
    """J_m(1) J_m(-1)^{-1} on the axis, J''=lam q q^T J, J(0)=0"""
    f=lambda t,s:np.concatenate([s[4:],(lam*np.outer([np.cos(om*t),np.sin(om*t)],[np.cos(om*t),np.sin(om*t)])@s[:4].reshape(2,2)).ravel()])
    e=[solve_ivp(f,(0,T),np.concatenate([np.zeros(4),np.eye(2).ravel()]),rtol=1e-11,atol=1e-13).y[:4,-1].reshape(2,2) for T in (1,-1)]
    return e[0]@np.linalg.inv(e[1])
if __name__=='__main__':
    A=jac(); ev,V=np.linalg.eigh((A+A.T)/2); p=V[:,-1]
    print('lam',lam,'turn rate',om,'w',w,'dist scale of c',Rc,'| A=J(b)J(a)^-1 =',np.round(A,4).tolist(),'| max <p,Ap> = %.4f'%ev[-1],'(flat: -1)')
    m=np.zeros(3); a=np.array([-1.,0,0]); b=np.array([1.,0,0])      # axis is a geodesic, m the midpoint
    def Phi(c,z,hint=[None]*3):
        v,e0=log(m,z); rz=exp(m,-v); d1,v1,e1=dist(c,z); d2,v2,e2=dist(c,rz); return d1-d2,rz,v1,max(e0,e1,e2)
    lo,hi=-.5,.5; C=lambda t:np.array([t,-Rc*p[0],-Rc*p[1]])
    flo=Phi(C(lo),a)[0]
    for _ in range(45):
        t=(lo+hi)/2; f=Phi(C(t),a)[0]
        if f*flo>0: lo=t
        else: hi=t
    c=C((lo+hi)/2); P0,_,v1,err=Phi(c,a); print('c =',c.tolist(),' Phi(a) = %.2e'%P0,' shooting residual %.1e'%err,' d(c,a)=%.6f'%length(c,v1))
    for s in (4*w,w,w/4,w/16,w/64):
        k=length(c,v1); zp,zm=exp(c,v1*(1+s/k)),exp(c,v1*(1-s/k)); fp,rp,_,e1=Phi(c,zp); fm,rm,_,e2=Phi(c,zm)
        print('s=%.3e  dPhi/ds = %+.4f   |R z+ - R z-|/(2s) = %.3f   residual %.1e'%(s,(fp-fm)/(2*s),np.linalg.norm(rp-rm)/(2*s),max(e1,e2)))
