#!/usr/bin/env python3
"""Exact squared-energy and Haar-variance second variations in 10 directions."""
from itertools import product,combinations,combinations_with_replacement
from fractions import Fraction as Q
from pathlib import Path
import numpy as np
from flint import fmpq_mat
import hashlib,json
from verify_D873_DPS48_full_tangent import raw

def main():
    T,ds,_=raw();A=T.reshape(48,3,4,4);sc=int(np.prod(ds))**2
    jet1=json.loads(Path('verify-D873-DPS48-full-tangent.json').read_text())
    jet2=json.loads(Path('verify-D875-DPS48-full-exact-second-order.json').read_text())
    A1=np.zeros((10,2304),dtype=np.int64)
    for i,b in enumerate(jet1['tangent_basis']):
        for k,x in b:A1[i,k]=x
    A1=A1.reshape(10,48,3,4,4)
    B2=np.zeros((55,2304),dtype=np.int64)
    for i,b in enumerate(jet2['second_order_coeffs']):
        for k,x in b:B2[i,k]=x
    B2=B2.reshape(55,48,3,4,4);den=jet2['second_order_common_denominator'];D=2*den
    pairs={tuple(z):j for j,z in enumerate(jet2['exact_second_order_monomials'])}
    gens=[]
    for k in range(3):
        for i,j in list(combinations(range(4),2))+[(i,i)for i in range(3)]:
            X=np.zeros((3,4,4),dtype=np.int64)
            if i==j:X[k,i,j]=1;X[k,3,3]=-1
            else:X[k,i,j]=X[k,j,i]=1
            gens.append(X)
    def L(G,T):
        return np.stack([G[j]@T[:,j]-T[:,j]@G[(j+1)%3]for j in range(3)],axis=1)
    A1=np.concatenate((A1,np.array([L(G,A)for G in gens])))
    Auv=A[:,0]@A[:,1]
    nu=(A*A).sum(axis=(2,3))
    n1=2*(A[None]*A1).sum(axis=(3,4))
    P1=np.array([E[:,0]@A[:,1]+A[:,0]@E[:,1]for E in A1])
    puv=(Auv*Auv).sum(axis=(1,2))
    pu1=2*(P1*Auv).sum(axis=(2,3))
    gPhi=sum(n1[:,:,i]*nu[:,(i+1)%3]*nu[:,(i+2)%3]for i in range(3))
    gPsi=pu1*nu[:,2]+puv*n1[:,:,2]
    assert not np.count_nonzero(gPhi.sum(axis=1)) and not np.count_nonzero(gPsi.sum(axis=1))
    phi=np.empty((37,37),dtype=object);psi=phi.copy();lane=phi.copy()
    p=np.prod(nu,axis=1)
    for i,j in combinations_with_replacement(range(37),2):
        X,Y=A1[i],A1[j]
        if j<10:B=B2[pairs[i,j]]*2
        elif i<10:B=D*L(gens[j-10],X)
        elif i==j:B=den*L(gens[i-10],X)
        else:B=den*(L(gens[j-10],X)+L(gens[i-10],Y))
        q=1 if i==j else 2
        n2=2*(A*B).sum(axis=(2,3))+q*D*(X*Y).sum(axis=(2,3))
        H=sum(n2[:,k]*nu[:,(k+1)%3]*nu[:,(k+2)%3]for k in range(3))
        for a,b in combinations(range(3),2):
            s=n1[i,:,a]*n1[j,:,b]
            if i!=j:s=s+n1[j,:,a]*n1[i,:,b]
            H+=s*nu[:,3-a-b]*D
        C=B[:,0]@A[:,1]+A[:,0]@B[:,1]+D*(X[:,0]@Y[:,1]+(Y[:,0]@X[:,1] if i!=j else 0))
        v2=2*(C*Auv).sum(axis=(1,2))+q*D*(P1[i]*P1[j]).sum(axis=(1,2))
        H1=v2*nu[:,2]+puv*n2[:,2]+D*(pu1[i]*n1[j,:,2]+(pu1[j]*n1[i,:,2]if i!=j else 0))
        scale=2 if i==j else 1
        f=Q(scale*int(H.sum()),D*sc);g=Q(scale*int(H1.sum()),D*sc)
        h=f/2-sum(Q(int(a)*int(b),int(pp)*4*sc)for a,b,pp in zip(gPhi[i],gPhi[j],p))
        phi[i,j]=phi[j,i]=f;psi[i,j]=psi[j,i]=g;lane[i,j]=lane[j,i]=h
    def report(X):
        gauge=fmpq_mat(27,27,[str(z)for z in X[10:,10:].reshape(-1)])
        beta=fmpq_mat(27,10,[str(z)for z in X[10:,:10].reshape(-1)])
        pure=fmpq_mat(10,10,[str(z)for z in X[:10,:10].reshape(-1)])
        L=pure-beta.transpose()*gauge.solve(beta)
        ds=lambda M:[str(fmpq_mat(k,k,[M[i,j]for i,j in product(range(k),repeat=2)]).det())for k in range(1,M.nrows()+1)]
        neg=[]
        r=L.nrows()
        for i in range(r):
            if L[i,i]<0:neg.append([i])
        return dict(gauge_positive=all(Q(z)>0 for z in ds(gauge)),effective_principal_minors=ds(L),
                    effective_hessian=list(map(str,L.entries())),negative_diagonal=neg)
    out={}
    for k,b in [('Phi',phi),('Haar_numerator',phi+2*psi),('lane_support',lane)]:
        out[k]=report(b)
        print(k,out[k]['gauge_positive'],[Q(x)>0 for x in out[k]['effective_principal_minors']],out[k]['negative_diagonal'],flush=True)
    s=json.dumps(out,indent=2)+'\n';Path('verify-D877-DPS48-full-stability-hessians.json').write_text(s)
    print(hashlib.sha256(s.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
