"""Variable projection in the last real C217/C220 class (g=1/(3gamma)).

Normalize ell=(1,1) by diagonal conjugation in the Q-adapted axes.  Four P-only
pairs are a GL4 factorization of the fixed rank-four P pencil; third linear forms
are recovered by linear least squares with fixed P/Q traces.  This is a pilot,
not a certificate in the absence of exact coefficients.
"""
from pathlib import Path
from itertools import product
import argparse,json,math
import numpy as np
from scipy.linalg import expm,qr
from scipy.optimize import least_squares
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--restarts',type=int,default=10)
P.add_argument('--nfev',type=int,default=250);P.add_argument('--seed',type=int,default=240)
a=P.parse_args()
rng=np.random.default_rng(a.seed)
E=np.eye(9).reshape(9,3,3)
B=np.array([E[0]+E[4],E[8],E[0]-E[4],E[1],E[3],E[2],E[5],E[6],E[7]])
T=np.einsum('aij,bjk,cki->abc',B,B,B)
q=np.eye(9)[1];p=np.eye(9)[0]
YY=np.eye(9)[7:9];XX=np.eye(9)[5:7]
qtrace=[q,q];ptrace=[p]*4
gamma=2/3
R0=0.5*np.diag([1.,-1.]);F0=np.sqrt(3)/2*np.array([[0.,1.],[-1.,0.]])
REPS=[];WT=[]
for z in product(range(9),repeat=3):
    orb=sorted(set((z,z[1:]+z[:1],z[2:]+z[:2])))
    if z==orb[0]:REPS.append(z);WT.append(math.sqrt(len(orb)))
ii,jj,kk=np.asarray(REPS).T;WT=np.asarray(WT)
def cyclic(a,b,c):
    return (a[ii]*b[jj]*c[kk]+a[jj]*b[kk]*c[ii]+a[kk]*b[ii]*c[jj])*WT
def linear(b,c):
    F=np.zeros((len(ii),7));Q=np.arange(len(ii))
    for k,i,j in ((ii,jj,kk),(jj,kk,ii),(kk,ii,jj)):
        u=k>=2;F[Q[u],k[u]-2]+=b[i[u]]*c[j[u]]
    return F*WT[:,None]
rhs0=T[ii,jj,kk]*WT-cyclic(q,q,q)/3 # q^3 once
masks4=np.where(~np.eye(4,dtype=bool))
B0=B[:,0:2,0:2]
def excep(G2):
    C=G2@R0@np.linalg.inv(G2);D=G2@F0@np.linalg.inv(G2)
    u=np.einsum('ij,tji->t',C,B0)
    v=np.einsum('ij,tji->t',D-2*C,B0)
    u[5:7]=1;v[5:7]=-2
    w=-u-v
    H=gamma*(np.outer(u[2:],v[2:])+np.outer(v[2:],w[2:])+np.outer(w[2:],u[2:]))
    M=T[0,2:,2:]-H
    R=rhs0-gamma*cyclic(p+u,p+v,p+w)
    return M,R,np.stack((p+u,p+v,p+w))
def assemble(x,G20,G40,I,J,verify=False):
    a0,b0,c0=x[:3];G2=G20@expm(np.array([[a0,b0],[c0,-a0]]))
    U=np.zeros((4,4));U[masks4]=x[3:]
    G4=G40@expm(U)
    M,R,Exc=excep(G2)
    L=M[:,J];want=M[I,:]
    try:
        K=np.linalg.solve(L[I,:],want)
        V=L@G4;W=np.linalg.solve(G4,K)
    except np.linalg.LinAlgError:
        return np.ones(len(ii))*1e5
    R0=R.copy();LL=[];cols=[]
    for f,b,c in zip(ptrace+qtrace, list(V.T)+list(YY[:,2:]), list(W)+list(XX[:,2:])):
        b=np.pad(b,(2,0));c=np.pad(c,(2,0))
        R0-=cyclic(f,b,c)
        LL.append(linear(b,c));cols.append((f,b,c))
    H=np.hstack(LL);Y,res,rank,s=np.linalg.lstsq(H,R0,rcond=2e-10)
    Z=R0-H@Y
    if not verify:return Z
    factors=[]
    for (f,b,c),t in zip(cols,Y.reshape(6,7)):
        f=f.copy();f[2:]=t
        factors.append([f,b,c])
    return Z,np.asarray(factors),G2,G4,Exc,rank,np.linalg.norm(M-V@W)
if __name__=='__main__':
 O=[];F=Path(a.out);best=np.inf
 for j in range(a.restarts):
    G20=expm(rng.normal(0,.35,(2,2)))@np.diag([1.,(-1.)**(j%2)])
    G40=np.eye(4) if j==0 else expm(rng.normal(0,.35,(4,4)))
    M,R,E0=excep(G20)
    _,_,J=qr(M,pivoting=True);J=J[:4]
    _,_,I=qr(M[:,J].T,pivoting=True);I=I[:4]
    assert np.linalg.matrix_rank(M,tol=1e-8)==4
    x=np.zeros(15)
    try:
        ans=least_squares(lambda y:assemble(y,G20,G40,I,J),x,bounds=(-5,5),max_nfev=a.nfev,
                          xtol=1e-11,ftol=1e-11,gtol=1e-11)
        Z,V,G2,G4,E0,r,delta=assemble(ans.x,G20,G40,I,J,True)
        er=float(np.linalg.norm(Z))
        z=dict(restart=j,residual=er,rank_linear=int(r),iterations=int(ans.nfev),reconstruction_delta=delta,
               optimizer=int(ans.status),max_coeff=float(max(np.max(np.abs(V)),np.max(np.abs(E0)))),exact=False)
        if er<best:
            best=er
            np.savez_compressed(F.with_suffix('.best.npz'),residual=er,regular=V,exceptional=E0,
                                cube=q,G2=G2,G4=G4,basis=B,gamma=gamma)
    except (ValueError,np.linalg.LinAlgError,OverflowError) as e:
        z=dict(restart=j,error=str(e))
    O.append(z);print(z,flush=True)
    F.write_text(json.dumps(dict(records=O,best=best if np.isfinite(best) else None,exact=False),indent=2))
    if best<1e-9:break
