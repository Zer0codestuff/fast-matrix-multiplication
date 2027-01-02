"""Scaled limit of g = N^2 dx^2 + |dy|^2, N = 1 + sum_k psi_k(x) lam w^2 phi(<q_k,y>/w), phi(s)=sqrt(1+s^2)-1
(K <= 0 because N is convex in y).  With y = w*eta, w -> 0 and psi_k -> delta at x_k, a geodesic near the x axis is
piecewise straight with slope jumps  lam phi'(<q_k,eta>) q_k.  m=(0,mu); z=exp_m(-e,-e nu); P = unit normal of L at m.
  Phi/w = P.(eta(-e)-eta(e)) + 2 e S,   S free (shift of m along the axis by O(w)).
Kicks at x=+-1, +-2 with q=(3/5,+-4/5), (3/5,-+4/5); symmetric under sigma(x,y1,y2)=(-x,y1,-y2).
Part A: exact rational crossing at mu=0, P=(1,0).  Part B: asymmetric Morse zero, Newton, then Krawczyk in Arb."""
import itertools, random, sys
from fractions import Fraction as Fr
import flint; from flint import arb, arb_mat, ctx
ctx.prec=200
X=[1,2]; C,S_=Fr(3,5),Fr(4,5)
Q={(+1,1):(C,S_),(+1,2):(C,-S_),(-1,1):(C,-S_),(-1,2):(C,S_)}
# --- Part A: J_11(e) for lam=20, phi''(0)=1
def J11(e,lam=20):
    J=[[Fr(0)]*2 for _ in range(2)]; V=[[Fr(1),Fr(0)],[Fr(0),Fr(1)]]; x=Fr(0)
    for k in (1,2):
        h=X[k-1]-x; J=[[J[i][j]+h*V[i][j] for j in range(2)] for i in range(2)]; x=Fr(X[k-1]); q=Q[1,k]
        r=[lam*(q[0]*J[0][j]+q[1]*J[1][j]) for j in range(2)]; V=[[V[i][j]+q[i]*r[j] for j in range(2)] for i in range(2)]
    return J[0][0]+(e-x)*V[0][0], V[0][0]
e0=Fr(1116,443); print('A: J_11 at e=1116/443:',J11(e0)[0],' slope dJ_11/de:',J11(e0)[1],' J_11(2)=',J11(Fr(2))[0])
# --- Part B: second order jets in (nu1,nu2,e) over Arb (or float)
class Jet:
    def __init__(s,c,g=None,h=None):
        z=arb(0); s.c=c; s.g=g or [z]*3; s.h=h or [[z]*3 for _ in range(3)]
    def __add__(s,o):
        if not isinstance(o,Jet): return Jet(s.c+o,s.g,s.h)
        return Jet(s.c+o.c,[a+b for a,b in zip(s.g,o.g)],[[a+b for a,b in zip(u,v)] for u,v in zip(s.h,o.h)])
    __radd__=__add__
    def __mul__(s,o):
        if not isinstance(o,Jet): return Jet(s.c*o,[a*o for a in s.g],[[a*o for a in u] for u in s.h])
        return Jet(s.c*o.c,[s.g[i]*o.c+s.c*o.g[i] for i in range(3)],[[s.h[i][j]*o.c+s.c*o.h[i][j]+s.g[i]*o.g[j]+s.g[j]*o.g[i] for j in range(3)] for i in range(3)])
    __rmul__=__mul__
    def __neg__(s): return s*(-1)
    def __sub__(s,o): return s+(-o)
def dphi(s):      # phi'(s)=s/sqrt(1+s^2) with two derivatives
    u=1+s.c*s.c; r=u.sqrt(); f1=1/(u*r); f2=-3*s.c/(u*u*r)
    return Jet(s.c/r,[f1*a for a in s.g],[[f1*s.h[i][j]+f2*s.g[i]*s.g[j] for j in range(3)] for i in range(3)])
def A(q): return arb(q.numerator)/arb(q.denominator) if isinstance(q,Fr) else arb(q)
def end(sign,mu,n1,n2,e,lam):   # eta and d eta/d(distance along the ray) at x = sign*e
    y=[Jet(mu[0]),Jet(mu[1])]; v=[n1*sign,n2*sign]; x=0
    for k in (1,2):
        h=X[k-1]-x; x=X[k-1]; y=[y[i]+v[i]*h for i in (0,1)]; q=[A(t) for t in Q[sign,k]]
        d=dphi(y[0]*q[0]+y[1]*q[1])*lam; v=[v[i]+d*q[i] for i in (0,1)]
    r=e+(-x); return [y[i]+v[i]*r for i in (0,1)],v
def system(u,mu,P,lam):
    o,z=arb(1),arb(0); n1=Jet(u[0],[o,z,z]); n2=Jet(u[1],[z,o,z]); e=Jet(u[2],[z,z,o])
    (am,vm),(ap,vp)=end(-1,mu,n1,n2,e,lam),end(1,mu,n1,n2,e,lam)
    F=(am[0]-ap[0])*P[0]+(am[1]-ap[1])*P[1]        # Phi/w without the term 2eS
    # F_nu=0 and F - e F_e = 0 ; then S=-F_e/2 gives Phi=dPhi=0.  Jacobian = diag(1,1,-e) Hess F
    G=[F.g[0],F.g[1],F.c-u[2]*F.g[2]]
    return G,[F.h[0],F.h[1],[-u[2]*t for t in F.h[2]]],F
def mid(M): return [[t.mid() for t in r] for r in M]
def newton(u,mu,P,lam,it=40):
    for _ in range(it):
        G,Jm,F=system(u,mu,P,lam)
        try: d=arb_mat(mid(Jm)).inv()*arb_mat([[g.mid()] for g in G])
        except ZeroDivisionError: return None
        st=max(abs(float(d[i,0])) for i in range(3)); f=min(1,.3/st) if st>0 else 1
        u=[(u[i]-d[i,0]*arb(f)).mid() for i in range(3)]
        if not(2<float(u[2])<50 and st<1e6): return None
        if st<1e-45: return u
    return None
def krawczyk(u,mu,P,lam,rad):
    box=[t+arb(0,rad) for t in u]; G,Jm,_=system(u,mu,P,lam); _,JB,F=system(box,mu,P,lam); Y=arb_mat(arb_mat(mid(Jm)).inv().tolist()); Y=arb_mat(mid(Y.tolist()))
    K=arb_mat([[t] for t in u])-Y*arb_mat([[g] for g in G])+(arb_mat(3,3,[int(i==j) for i in range(3) for j in range(3)])-Y*arb_mat(JB))*arb_mat([[arb(0,rad)]]*3)
    return all(box[i].contains_interior(K[i,0]) for i in range(3)),F
if __name__=='__main__':
    import numpy as np; seed=int(sys.argv[1]) if len(sys.argv)>1 else 1; random.seed(seed); found=[]; P=[arb(1),arb(0)]   # P=(1,0): the excess length from c is the same for a and b
    for t in range(2500):
        lam=arb(random.choice([15,20,25,30,40])); mu=[arb(str(round(random.gauss(0,1),2))) for _ in (0,1)]
        u=newton([arb(random.gauss(0,.6)),arb(random.gauss(0,.6)),arb(random.uniform(2.05,4))],mu,P,lam)
        if u is None: continue
        _,_,F=system(u,mu,P,lam); ev=np.linalg.eigvalsh(np.array([[float(x) for x in r] for r in F.h])); q=min(abs(ev))/max(abs(ev))
        found.append((q,float(lam),[float(x) for x in mu],[float(x) for x in u],-float(F.g[2])/2,ev,u,mu,lam))
    found.sort(key=lambda f:-f[0]); print('B: Newton solutions with P=(1,0):',len(found))
    for f in found[:4]: print('  |ev|min/max %.3f lam %g mu %s (nu1,nu2,e)=%s S=%.4f Hess eig %s'%(f[0],f[1],f[2],np.round(f[3],5),f[4],np.round(f[5],3)))
    if found:
        u,mu,lam=found[0][6:]; ok,F=krawczyk(u,mu,P,lam,1e-12); H=F.h
        print('  Krawczyk, box radius 1e-12: unique zero certified',ok,'; on the box det Hess F =',arb_mat(H).det().str(8),' H_11 =',H[0][0].str(8),' H_33 =',H[2][2].str(8))
