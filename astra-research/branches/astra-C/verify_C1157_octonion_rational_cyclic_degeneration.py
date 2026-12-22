#!/usr/bin/env python3
"""Find/verify exact rational tangent-orbit + orbit + fixed cyclic-seven decomposition.
Fourier phase generation seeds DATA ONLY; 512 Brent checks use Fraction exactly.
"""
from fractions import Fraction as Q
import itertools, json
from pathlib import Path
import numpy as np
from scout_C1152_jain25_remove_one import data
from scout_C1154_octonion_cyclic7 import order7

def generate():
    om=np.exp(2j*np.pi/7)
    qr=(-1+1j*np.sqrt(7))/2
    rr=(-3+1j*np.sqrt(7))/4
    ze=np.array([1j*rr,1j,1j*rr])
    dm=[2,4,1];sm=[1,4,3];si=[1,1,-1];qq=[qr,qr,-qr.conjugate()]
    def g(i,k):
        j,l=[m for m in range(3) if m!=i]
        return 2*(1+om**(-dm[j]*k)+om**(dm[l]*k))+2*si[j]*si[l]*om**((sm[l]-sm[j])*k)*qq[i].real
    AA=np.zeros((3,7),complex);ZZ=np.zeros((3,7),complex)
    AA[:,0]=ze.imag
    Z0=ze*qq
    ZZ[:,0]=Z0.imag
    for k in (1,2,4):
        AA[0,k]=np.sqrt(7)/g(1,k)*np.conj(ze[1])
        AA[1,k]=np.sqrt(7)/g(0,k)*ze[0]
        AA[2,k]=1
        ZZ[:,k]=np.array(si)*qr*om**(-k*np.array(sm))*AA[:,k]
        AA[:,7-k]=np.conj(AA[:,k]);ZZ[:,7-k]=np.conj(ZZ[:,k])
    A0=np.column_stack([ze.real/np.sqrt(7),np.fft.ifft(AA,axis=1).real])
    Z=np.column_stack([Z0.real/np.sqrt(7),np.fft.ifft(ZZ,axis=1).real])
    aa,zz=[[[Q(float(x)).limit_denominator(10000) for x in row] for row in X] for X in (A0,Z)]
    assert np.max(abs(np.array(aa,dtype=float)-A0))<1e-10
    assert np.max(abs(np.array(zz,dtype=float)-Z))<1e-10
    return aa,zz

def contract_mixed(A,V,Z,T):
    shift=lambda i,s: ((i-1-s)%7+1) if i else 0
    rem={}
    for i,j,k in itertools.product(range(8),repeat=3):
        value=Q(T[i,j,k].item())
        for s in range(7):
            a,b,c=shift(i,s),shift(j,s),shift(k,s)
            value-=V[0][a]*A[1][b]*A[2][c]+A[0][a]*V[1][b]*A[2][c]+A[0][a]*A[1][b]*V[2][c]+Z[0][a]*Z[1][b]*Z[2][c]
        rem[i,j,k]=value
    for i,j,k in rem:
        assert rem[i,j,k]==rem[int(i!=0),int(j!=0),int(k!=0)], ("not fixed",i,j,k,rem[i,j,k])
    return [[[rem[i,j,k] for k in range(2)] for j in range(2)] for i in range(2)]

def det(M):return M[0][0]*M[1][1]-M[0][1]*M[1][0]

def main():
    _,T=data();TT,ids,si=order7(T)
    aa,zz=generate()
    rolls=(2,4,1)
    vv=[[2*row[0]]+[2*row[((i-1-r)%7)+1] for i in range(1,8)] for row,r in zip(aa,rolls)]
    R=contract_mixed(aa,vv,zz,TT)
    q0,q2=det(R[0]),det(R[1])
    q1=det([[R[0][i][j]+R[1][i][j] for j in range(2)] for i in range(2)])-q0-q2
    disc=q1*q1-4*q0*q2
    print("A",aa,"Z",zz,"V",vv,"fixed",R,"det_coeff",q0,q1,q2,"disc",disc,sep="\n",flush=True)
    Path("C-FMM-1157-OCTONION-EXACT-RATIONAL-TANGENT-CERTIFICATE.json").write_text(json.dumps(dict(old_ids=ids,signs=si,base=aa,
        finite=zz,derivative=vv,fixed=R,fixed_det=(q0,q1,q2),discriminant=disc,verified_Brent_entries=512),default=str,indent=2)+"\n")
if __name__=="__main__":
    main()
