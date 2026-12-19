"""Exact coalesced prefixes + real mixed completion with odd identity preserved analytically."""
import argparse,glob,json
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import numpy as np
from sympy import Matrix
from scipy.optimize import least_squares
from fmm_involution_hk_circuit import GX,HX,GY,HY,GZ,HZ,TRUTH,Pilot

def prefix(A,Y,C,g,I,J,p,q,fix,B):
    A1=np.array([[Q(x) for x in g['A'][i]] for i in I],dtype=object)
    C1=np.array([[Q(x) for x in g['C'][j]] for j in J],dtype=object)
    s=[Q(1)]+([p] if len(I)==2 else [])
    t=[Q(1)]+([q] if len(J)==2 else [])
    An=np.array(s,dtype=object)@A1;Cn=np.array(t,dtype=object)@C1
    V=sum((s[ii]*t[jj]*np.array([Q(x) for x in g['coeffs'][len(g['C'])*i+j]],dtype=object)
           for ii,i in enumerate(I) for jj,j in enumerate(J)),start=np.zeros(11,dtype=object))
    if any(not V[w] for w in B if w!=11):return None
    if len(set(np.flatnonzero(V))|{11})!=4:return None
    ext1=np.vstack((A,An));ext2=np.vstack((C,Cn));Y=np.vstack((Y,np.zeros(4,dtype=object)))
    T=np.hstack((V,Q(-1)));K=np.column_stack((Y,T))
    M=np.array([np.outer(a,c).ravel() for a,c in zip(ext1,ext2)],dtype=object).T
    assert len(Matrix(M.tolist()).nullspace())==1 and not (M@T).any()
    assert set(B)=={i for i in range(12) if T[i] and i not in fix}
    F=np.zeros((12,3,9),dtype=object)
    F[:,0,GX],F[:,1,GY],F[:,2,GZ]=ext1,K,ext2
    for j,i in enumerate(B):
        F[i,0,HX[j]]=Q(1);F[i,2,HZ[j]]=1/T[i]
    S=np.ones((3,9),dtype=int);S[0,HX]=S[1,HY]=S[2,HZ]=-1
    M=np.zeros((9,9,9),dtype=object)
    for i in range(12):
        if i not in fix:F[i,1]*=Q(1,2)
        for X in (F[i],F[i]*S) if i not in fix else (F[i],):
            a,y,c=X;M+=a[:,None,None]*y[None,:,None]*c[None,None,:]
    I0=np.ix_(GX,GY,GZ);I1=np.ix_(HX,[8],HZ)
    assert np.array_equal(M[I0],TRUTH[I0]) and np.array_equal(M[I1],TRUTH[I1])
    return ext1,Y,ext2,T,F

class ConstOdd:
    def __init__(self,M):
        self.M=M
        self.J=M.i
        self.K=[i for i in range(10) if i not in self.J]
        self.w=M.t[self.J]
    def pack(self,z,wantJ=False):
        P=z[:30].reshape(10,3);q=z[30:].reshape(7,3)
        Q0=np.empty((10,3));Q0[self.K]=q
        N=np.linalg.inv(P[self.J].T);Q0[self.J]=N/self.w[:,None]
        lam=-((P*Q0).sum(axis=1)@self.M.Y)/3
        zz=np.hstack((P.ravel(),Q0.ravel(),lam))
        if not wantJ:return zz
        r=np.zeros((64,51));r[:30,:30]=np.eye(30)
        for u,i in enumerate(self.K):r[30+3*i:30+3*i+3,30+3*u:30+3*u+3]=np.eye(3)
        for i,k in enumerate(self.J):
            for j in range(3):
                dN=-np.outer(N[:,j],N[i])
                for s,t in enumerate(self.J):
                    r[30+3*t:30+3*t+3,3*k+j]=dN[s]/self.w[s]
        for j in range(51):
            dP=r[:30,j].reshape(10,3);dQ=r[30:60,j].reshape(10,3)
            r[60:,j]=-((dP*Q0+P*dQ).sum(axis=1)@self.M.Y)/3
        return zz,r
    def fun(self,z):
        return self.M.calc(self.pack(z))
    def jac(self,z):
        zz,r=self.pack(z,True)
        return self.M.jac(zz)@r

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--starts',type=int,default=2)
    P.add_argument('--gn',type=int,default=250);P.add_argument('--cases',type=int,default=20);a=P.parse_args()
    base=json.loads(Path('C-FMM-78-HK-coalescence-exact-seeds.json').read_text())
    segre={}
    for f in sorted(glob.glob('C-FMM-78-HK-coalescence-segre-*.json')):
        for d in json.loads(Path(f).read_text()):segre[d['id']]=d
    data=json.loads(Path('C-FMM-80-HK-coalesced-all-contraction-dimensions.json').read_text())
    rng=np.random.default_rng(8149);P0=Path(a.out);o=[];B=[];best=float('inf')
    R=[]
    for d in data:
        if not d['remaining']:continue
        id,rect=d['id'],d['rect'];g=segre[id]['rectangles'][rect]
        A,Y,C=(np.array([[Q(x) for x in r] for r in base[id][k]],dtype=object) for k in ('A','Y','C'))
        for u,v in [(1,1),(-1,1),(2,1),(-2,1),(Q(1,2),1)]:
            p=prefix(A,Y,C,g,d['Aindices'],d['Cindices'],u,v,d['fix'],d['basis'])
            if p is None:continue
            R.append((d,u,v,p))
    rng.shuffle(R)
    for d,u,v,p in R[:a.cases]:
        AA,Y,CC,t,F=p
        B.append(dict(id=d['id'],rect=d['rect'],fix=d['fix'],basis=d['basis'],ratio=[str(u),str(v)],
                      checked=189,representatives=[[[str(x) for x in y] for y in z] for z in F]))
    P0.with_suffix('.exact-prefixes.json').write_text(json.dumps(B,indent=2))
    for k,(d,u,v,p) in enumerate(R[:a.cases]):
        AA,Y,CC,t,F=p
        M=Pilot(*(np.asarray(x,dtype=float) for x in (AA,Y,CC,t)),d['basis'],d['fix'])
        N=ConstOdd(M)
        for h in range(a.starts):
            z=rng.normal(scale=.5,size=51)
            z[:30].reshape(10,3)[N.J]=np.eye(3)+rng.normal(scale=.2 if h else .03,size=(3,3))
            g=rng.normal(size=len(z));g/=np.linalg.norm(g);eps=1e-6
            assert np.linalg.norm(N.jac(z)@g-(N.fun(z+eps*g)-N.fun(z-eps*g))/(2*eps))<1e-5
            opt=least_squares(N.fun,z,jac=N.jac,max_nfev=a.gn,ftol=1e-12,gtol=1e-12,xtol=1e-12)
            val=float(np.linalg.norm(N.fun(opt.x)))
            pp,qq,yy,ww=M.calc(N.pack(opt.x),True)
            err=np.linalg.norm(np.einsum('i,ia,ib->ab',M.t,pp,qq)-np.eye(3))
            row=dict(id=d['id'],fix=d['fix'],basis=d['basis'],ratios=[str(u),str(v)],start=h,error=val,odd_identity_error=float(err),
                     max=float(max(np.max(np.abs(x)) for x in [pp,qq,yy,ww])))
            o.append(row);print(row,flush=True)
            if val<best:
                best=val;np.savez_compressed(P0.with_suffix('.best.npz'),P=pp,Q=qq,Y0=yy,Y1=ww,A=AA.astype(float),C=CC.astype(float),t=t.astype(float),fix=d['fix'],basis=d['basis'])
            P0.write_text(json.dumps(dict(records=o,best=best,exact=False),indent=2))
