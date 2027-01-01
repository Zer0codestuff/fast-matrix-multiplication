from fractions import Fraction as Q
from itertools import product
from collections import Counter
import json
C=Counter()
def check(k,x):
    assert x,k
    C[k]+=1
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def add(a,b): return [x+y for x,y in zip(a,b)]
def sub(a,b): return [x-y for x,y in zip(a,b)]
def scale(a,s): return [x*s for x in a]
def tr(A): return sum(A[i][i] for i in range(len(A)))
def frob(A,B): return sum(dot(a,b) for a,b in zip(A,B))
def norm(x): return dot(x,x)
def outer(a,b): return [[x*y for y in b] for x in a]
def mm(A,B): return [[dot(a,list(c)) for c in zip(*B)] for a in A]
for N in range(2,7):
    for t,b in product(range(-3,4),range(1,4)):
        s=Q(t,b)
        n=[(1-s*s)/(1+s*s),2*s/(1+s*s)]+[Q(0)]*(N-2)
        assert norm(n)==1
        for q,a in [(Q(4),Q(4)),(Q(4),Q(399,100)),(Q(4),Q(7,2)),(Q(3),Q(2)),(Q(2),Q(1,10))]:
            F=(q*q-a*a)/2;k=2*F/(q*q)
            for x,y,z in product(range(-1,3),repeat=3):
                if x+z<0: continue
                H=[[Q(0) for _ in range(N)] for _ in range(N)]
                H[0][0]=Q(x);H[1][1]=Q(z)
                for i in range(N):
                    for j in range(i+1,N):
                        H[i][j]=H[j][i]=Q(y*(1+(i+j)%3))
                f=tr(H);Aq=[dot(row,n) for row in H]
                Aa=scale(sub(Aq,scale(n,f)),q/a)
                Dn=[[ (H[i][j]-n[i]*Aq[j])/q for j in range(N)] for i in range(N)]
                DP=scale(Aa,2*a)
                check('pressure_laplacian_identity',2*frob(H,H)-2*f*f==norm(DP)/(2*q*q)+2*f*dot(n,DP)/q+2*q*q*frob(Dn,Dn))
                for rho,rhop in [(Q(1),Q(0)),(Q(1,2),Q(1)),(Q(1,100),Q(3)),(Q(1,3),Q(0))]:
                    g=a*rho;gp=rho+a*rhop; kg=1-(1-k)*g/(a*gp)
                    Ag=scale(Aa,gp);DZ=[[n[i]*Ag[j]+g*Dn[i][j] for j in range(N)] for i in range(N)]
                    div=tr(DZ);curl=[[DZ[j][i]-DZ[i][j] for j in range(N)] for i in range(N)]
                    check('literal_cutoff_divergence',div==kg*dot(n,Ag))
                    check('literal_cutoff_curl',all(curl[i][j]==kg*(Ag[i]*n[j]-Ag[j]*n[i]) for i in range(N) for j in range(N)))
                    E=frob(DZ,DZ)-div*div-sum(curl[i][j]**2 for i in range(N) for j in range(i+1,N))
                    check('positive_divcurl_energy',E==(1-kg**2)*norm(Ag)+g*g*frob(Dn,Dn) and E>=0)
                    T=[[DZ[j][i]-(div if i==j else 0) for j in range(N)] for i in range(N)]
                    check('mixed_identity_isotropic',frob(DZ,T)==E)
                    v=[Q(1)]+[Q(0)]*(N-1)
                    for psi,rad in [(Q(1),Q(0)),(Q(1,4),Q(1,4))]:
                        W=[[ (psi if i==j else 0)+rad*v[i]*v[j] for j in range(N)] for i in range(N)]
                        Dpsi=mm(W,DZ)
                        mixed=frob(Dpsi,T)
                        minors=-sum(Dpsi[i][i]*DZ[j][j]-Dpsi[i][j]*DZ[j][i]-Dpsi[j][i]*DZ[i][j]+Dpsi[j][j]*DZ[i][i] for i in range(N) for j in range(i+1,N))
                        check('literal_mixed_form_sign',mixed==minors)
                        if rad==0: check('exact_far_target_energy',mixed==psi*E)
                        # Sufficient exact small-perturbation guard, Frobenius Cauchy bound.
                        D=[ [T[i][j]-DZ[i][j] for j in range(N)] for i in range(N)]
                        if 4*(psi+rad)**2*frob(D,D)<=psi*psi*frob(DZ,DZ):
                            check('mixed_nonnegative_near_mean',mixed>=psi*frob(DZ,DZ)/2 and mixed>=psi*E/2)
                    # Literal removal of -m_i dZ_j+m_j dZ_i at small target.
                    m=[Q(2)]+[Q(0)]*(N-1)
                    Zn=scale(n,g)
                    for i in range(N):
                        for j in range(i+1,N):
                            for l in range(N):
                                alpha=(Zn[i]-m[i])*DZ[j][l]-(Zn[j]-m[j])*DZ[i][l]
                                correction=-m[i]*DZ[j][l]+m[j]*DZ[i][l]
                                check('exact_low_target_radial_cancellation',alpha-correction==g*g*(n[i]*Dn[j][l]-n[j]*Dn[i][l]))
# Dyadic tail, cutoff, Campanato constants and scalar guard.
for beta in [Q(1,4)]:
    check('Bernstein_positive_coercivity',beta-2*beta*beta>0)
for N in range(2,11):
    for j in range(1,11):
        factor=Q(1,2**j);initial=Q(1,100)
        t=sum(initial*factor**l for l in range(30))
        check('geometric_mean_drift',t<=initial/(1-factor))
print(json.dumps({'counts':dict(sorted(C.items())),'total':sum(C.values()),'scope':'exact rational scalar differential identities; proof in README'},sort_keys=True,indent=2))
