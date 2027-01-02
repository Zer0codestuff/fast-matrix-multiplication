"""Real smooth metric check of the certified zero of kicked_slice.py.  g = N^2dx^2+|dy|^2,
N = 1 + sum_k psi_h(x-x_k) lam w^2 phi(<q_k,y>/w), psi_h = (35/32h)(1-(x/h)^2)^3.  True distance d(c,.) by shooting.
Solves Phi=0, dPhi=0 for (nu1,nu2,e,S), m=(wS,w mu), Phi(z)=d(c,z)-d(c,R_m z), z=exp_m(-e(1,w nu)); prints the Hessian/w.
Args: w h R"""
import sys, numpy as np
from scipy.integrate import solve_ivp
w,h,R=map(float,sys.argv[1:4]); lam=25.; mu=np.array([-.19,-.17]); P=np.array([1.,0.]); P/=np.linalg.norm(P)
K=[(1,.6,.8),(2,.6,-.8),(-1,.6,-.8),(-2,.6,.8)]; c=np.array([0,-R*P[0]/w,-R*P[1]/w])      # y is stored as eta=y/w
def rhs(t,s):
    x,e1,e2,px,p1,p2=s; n=1.;nx=0.;g1=g2=0.       # p = covector of y-velocity (true units)/w
    for xk,a,b in K:
        u=(x-xk)/h
        if abs(u)<1:
            f=35/(32*h)*(1-u*u)**3; fx=35/(32*h)*3*(1-u*u)**2*(-2*u)/h; q=a*e1+b*e2; r=np.sqrt(1+q*q); ph=q*q/(1+r)
            n+=f*lam*w*w*ph; nx+=fx*lam*w*w*ph; g1+=f*lam*q/r*a; g2+=f*lam*q/r*b
    k=px*px/n**3; return [px/n**2,p1,p2,nx*k,g1*k,g2*k]
def flow(z,v):       # exp_z(v), v=(vx, vy/w); returns endpoint and covector (px,py/w), z away from the kicks (N=1)
    s=solve_ivp(rhs,(0,1),[*z,*v],method='DOP853',rtol=1e-12,atol=1e-13,max_step=.25*h/max(abs(v[0]),.05*1)).y[:,-1]; return s[:3],s[3:]
def rho(z,g):        # shooting from c with guess g
    for _ in range(12):
        y,p=flow(c,g); r=z-y; J=np.array([(flow(c,g+d)[0]-y)/d[i] for i,d in enumerate(np.diag([1e-5,1e-5/w,1e-5/w]))]).T
        st=np.linalg.solve(J,r); g=g+st
        if np.linalg.norm(st*[1,w,w])<1e-11: break
    L=np.sqrt(g[0]**2+w*w*(g[1]**2+g[2]**2)); y,p=flow(c,g); return L+(p[0]*(z-y)[0]+w*w*p[1:]@(z-y)[1:])/L, np.array([p[0],*(w*w*p[1:])])/L, g
ga=gb=None
def F(U):            # (Phi, grad_(nu,e) Phi, dPhi/dS by nothing) all divided by w
    global ga,gb
    n,e,S=U[:2],U[2],U[3]; m=np.array([w*S,*mu]); v=e*np.array([1,*n])
    a,b=flow(m,-v)[0],flow(m,v)[0]
    da,ua,ga=rho(a,a-c if ga is None else ga); db,ub,gb=rho(b,b-c if gb is None else gb); G=[]
    for i in range(3):
        t=1e-4; D=[]
        for s in (t,-t):
            V=U.copy(); V[i]+=s; vv=V[2]*np.array([1,V[0],V[1]]); D.append((flow(m,-vv)[0],flow(m,vv)[0]))
        G.append((ua@(D[0][0]-D[1][0])-ub@(D[0][1]-D[1][1]))/(2*t))
    return np.array([(da-db)/w,*(np.array(G)/w)])
U=np.array([.37914,.09768,2.3192,-1.0611*R])   # certified limit zero, S scales with R
for it in range(8):
    f=F(U); J=np.array([(F(U+d)-f)/1e-4 for d in np.eye(4)*1e-4]).T; st=np.linalg.solve(J,-f); U=U+st; print('it',it,'residual',np.abs(f).max().round(9),'U',U.round(6),flush=True)
    if np.abs(st).max()<3e-5: break
H=np.array([(F(U+d)[1:]-F(U-d)[1:])/2e-4 for d in np.eye(4)[:3]*1e-4]); print('final Phi/w, dPhi/w:',F(U).round(8)); print('Hessian/w',H.round(2).tolist(),'eig',np.linalg.eigvalsh((H+H.T)/2).round(3),'asym',abs(H-H.T).max().round(5))
