"""Same Hadamard family as hadamard_slice.py, c=(0,-Rc,0) on the fixed axis of the isometry
sigma(x,y1,y2)=(-x,y1,-y2), which exchanges a=(-1,0,0) and b=(1,0,0).  Then Phi_m(a)=0 and the axial
derivative vanishes identically.  Tunes lam so that the whole gradient of
Phi_m(z)=d(c,z)-d(c,R_m z) vanishes at a, and reports the Hessian there.
Args: om w Rc lam_lo lam_hi"""
import numpy as np, sys
args=[float(t) for t in sys.argv[1:6]]; om,w,Rc,lo,hi=args
src=open('hadamard_slice.py').read().split("if __name__")[0].replace("len(sys.argv)>4","False")
exec(src); om,w,Rc=args[:3]
m=np.zeros(3); a=np.array([-1.,0,0]); b=-a; c=np.array([0.,-Rc,0.])
def setup(l):
    global lam; lam=l
    A=jac(); va,ea=log(c,a); vb,eb=log(c,b)
    return A,va,vb
def terminal(v):       # unit covector of grad d_c at the endpoint, transverse part
    L=np.linalg.norm(v); s=solve_ivp(rhs,(0,1),np.concatenate([c,v]),method='DOP853',rtol=1e-12,atol=1e-14,max_step=.02/L*max(1,L/2)).y[:,-1]
    return s[3:]/length(c,v)
def grad(l):           # exact first variation: dPhi(v) = <p_a,v> - <p_b, dR_m v>, dR_m = A transversally, -1 axially
    A,va,vb=setup(l); pa,pb=terminal(va),terminal(vb)
    return np.array([pa[0]+pb[0],*(pa[1:]-A.T@pb[1:])]),A,va,vb
ls=np.linspace(lo,hi,9); g=[grad(l)[0] for l in ls]
for l,x in zip(ls,g): print('lam %.3f  grad Phi(a) = (%+.1e, %+.5f, %+.5f)'%(l,*x))
k=[i for i in range(8) if g[i][2]*g[i+1][2]<0]
if not k: sys.exit('no sign change')
l0,l1=ls[k[0]],ls[k[0]+1]; s0=g[k[0]][2]
for _ in range(36):
    l=(l0+l1)/2; f=grad(l)[0][2]
    if f*s0>0: l0=l
    else: l1=l
G,A,va,vb=grad(l); print('lam* = %.12f  grad = '%l,G,' A =',np.round(A,4).tolist())
def Phi(z):
    v,e=log(m,z,V0); rz=exp(m,-v); d1,_,e1=dist(c,z,va); d2,_,e2=dist(c,rz,vb); return d1-d2
V0,_=log(m,a); print('Phi(a) = %.1e'%Phi(a))
for s in (w/400,w/800,w/1600):  # R_m stretches by |A|~43, so steps must be << w/43
    E=np.eye(3)*np.array([s*10,s,s])[:,None]; H=np.zeros((3,3)); f0=Phi(a); D=np.zeros(3)
    P={}
    for i in range(3):
        fp,fm=Phi(a+E[i]),Phi(a-E[i]); H[i,i]=fp+fm-2*f0; D[i]=(fp-fm)/2
        for j in range(i): H[i,j]=H[j,i]=(Phi(a+E[i]+E[j])+Phi(a-E[i]-E[j])-Phi(a+E[i]-E[j])-Phi(a-E[i]+E[j]))/4
    S=np.array([s*10,s,s]); print('step %.1e: finite-difference gradient'%s,np.round(D/S,5),' Hessian',np.round(H/np.outer(S,S),3).tolist(),' eigenvalues',np.round(np.linalg.eigvalsh(H/np.outer(S,S)),3))
