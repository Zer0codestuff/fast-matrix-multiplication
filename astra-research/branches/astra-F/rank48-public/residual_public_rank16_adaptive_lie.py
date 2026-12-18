#!/usr/bin/env python3
'''Detect adaptive local Lie motions at non-base rational-axis points; exact reconstruction pursued on positive candidates.'''
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import sys,json,time,numpy as np
from residual_public_rank16_exact_tangents import chart,D
from residual_public_rank16_obstructions import eliminate,mod
from residual_public_rank16_two_step import decode
from residual_public_rank16_verify_rational_curves import ev
P=65521

def modbasis(B,W):
    B={i:v for i,v in B}
    for x in W:
        x=list(map(int,x))
        for i,b in sorted(B.items()):
            v=x[i]
            if v:x=[(y-v*z)%P for y,z in zip(x,b)]
        if not any(x):continue
        i=next(i for i,v in enumerate(x) if v);u=pow(x[i],-1,P);x=tuple(y*u%P for y in x)
        for j,b in list(B.items()):
            if b[i]:B[j]=tuple((a-b[i]*v)%P for a,v in zip(b,x))
        B[i]=x
        if len(B)==4:break
    return tuple(sorted(B.items()))

def null(B):
    D0={i for i,v in B}
    for j in range(4):
        if j not in D0:
            y=[0]*4;y[j]=1
            for i,v in B:y[i]=(-v[j])%P
            yield y

def main(axis,x):
    n='4x4x4_48_201';W,C,K=chart(n);J=json.loads((D/(n+'_public_rank16_verified_rational_curves_20_reparam.json')).read_text())+json.loads((D/(n+'_public_rank16_verified_rational_curves_20.json')).read_text());K0={}
    for r in J:K0.setdefault(tuple(r['direction']),r)
    GG=json.loads((D/'public_rank16_local_generators.json').read_text());d=tuple(GG[axis]['direction']);S=K0[d];Z=decode(S['curves']);x=F(x)
    Y=[[[ev(a,x)/ev(b,x) for a,b in f] for f in t] for t in Z];X=[[[mod(a,P) for a in b] for b in t] for t in Y]
    Q0=[tuple(z) for z in product(range(8),repeat=3)];A=np.array([[X[h][(m+1)%3][z[(m+1)%3]]*X[h][(m+2)%3][z[(m+2)%3]]%P if z[m]==j else 0 for z in Q0] for h,m,j in K],dtype=np.int64).T.copy()
    r,U,_=eliminate(A,P);assert r==348;F0=sorted(set(range(352))-set(U));V=np.zeros((4,16,3,8),dtype=np.int64)
    for q,f in enumerate(F0):
        z=[0]*352;z[f]=1
        for i,j in enumerate(U):z[j]=(-int(A[i,f]))%P
        for v,(j,m,k) in zip(z,K):V[q,j,m,k]=v
    C0=[modbasis((),V[:,i,:,:].reshape(4,24).T.tolist()) for i in range(16)]
    L={()}
    for i in range(16):L|={v for t in list(L) if len(v:=modbasis(t,[r for j,r in C0[i]]))<4}
    print('point',axis,str(x),'mod tangent dimension',4,'distinct frozen-support subspaces',len(L),flush=True);done=[];tic=time.monotonic()
    for U in sorted(L,key=lambda s:-len(s)):
        S0=list(null(U));M=np.einsum('ij,jkmn->ikmn',np.array(S0,dtype=np.int64),V)%P
        fixed=[i for i in range(16) if not np.any(M[:,i,:,:])]
        if not fixed:continue
        I=[j for j in range(16) if j not in fixed];dim=len(S0)
        W=np.zeros((24*len(I),192+2*len(I)),dtype=np.int64);Y0=np.zeros((24*len(I),dim),dtype=np.int64)
        for k,m,u in product(range(len(I)),range(3),range(8)):
            h=I[k];i=(3*k+m)*8+u;f=X[h][m];W[i,64*m+8*u:64*m+8*(u+1)]=f
            if m<2:W[i,192+2*k+m]=-f[u]
            else:W[i,192+2*k:192+2*k+2]=f[u]
            Y0[i,:]=M[:,h,m,u]
        r,_,_=eliminate(W,P,Y0);q,_,_=eliminate(Y0[r:].copy(),P);null0=dim-q
        if null0:
            old=set(fixed).isdisjoint(GG[axis]['changed_terms']);print('candidate local moving direction at new point, fixed',fixed,'nullity',null0,'compatible with just old axis',old and null0==1,flush=True)
            done.append({'fixed':fixed,'nullity':null0,'could_be_old_axis':old and null0==1,'tangent_parameter_basis':S0,'witness_rank':r})
    print('complete mod search',len(done),'motions','elapsed',round(time.monotonic()-tic,1),flush=True)
    (D/(n+'_public_rank16_adaptive_lie_axis'+str(axis)+'.json')).write_text(json.dumps({'axis':axis,'point':str(x),'prime':P,'channel':len(L),'successes':done},separators=(',',':'))+'\n')
if __name__=='__main__':main(int(sys.argv[1]) if len(sys.argv)>1 else 0,sys.argv[2] if len(sys.argv)>2 else '1')
