"""Exact HK circuit augmentation and fixed-even-slice variable-projection pilot."""
import argparse,glob,json,hashlib
from fractions import Fraction
from itertools import product,combinations
from pathlib import Path
import numpy as np
from scipy.optimize import least_squares

def dense_source(path):
    j=json.loads(Path(path).read_text()); assert j['n']==[2,2,3] and j['m']==11
    if 'u_fresh' not in j:
        u,v,w=[np.asarray(j[x],dtype=np.int64) for x in 'uvw']
    else:
        def dense(x,n):
            D=list(np.eye(n,dtype=np.int64))
            def co(row):
                return sum((c['value']*D[c['index']] for c in row),start=np.zeros(n,dtype=np.int64))
            for row in j[f'{x}_fresh']: D.append(co(row))
            return np.array([co(r) for r in j[x]])
        u,v,w=dense('u',4),dense('v',6),dense('w',11).T
    A,Y,C=w,u,v
    assert tuple(map(np.shape,(A,Y,C)))==((11,6),(11,4),(11,6))
    truth=np.zeros((6,4,6),dtype=int)
    for i,b,c in product(range(3),range(2),range(2)):
        truth[2*i+b,2*b+c,3*c+i]=1
    assert np.array_equal(np.einsum('ia,ib,ic->abc',A,Y,C),truth)
    return A,Y,C,truth

def all_circuits(A,Y,C):
    for side in ('X','Z'):
        U,V=(A,C) if side=='X' else (C,A)
        for i,j in combinations(range(11),2):
            pivot=np.flatnonzero(U[i])[0]; scl=Fraction(int(U[j,pivot]),int(U[i,pivot]))
            if not scl or not np.array_equal(U[i]*scl,U[j]):continue
            vect=V[i]+V[j]*scl
            if not np.any(vect):continue
            d=1
            for z in vect:d=np.lcm(d,z.denominator)
            UU=np.vstack((U,U[i])); VV=np.vstack((V,np.array(vect*d,dtype=np.int64)))
            AA,CC=(UU,VV) if side=='X' else (VV,UU)
            YY=np.vstack((Y,np.zeros(4,dtype=int)))
            t=np.zeros(12,dtype=int); t[i]=t[j]=d;t[11]=-1
            yield side,(i,j,11),AA,YY,CC,t

GX=np.array([0,1,3,4,6,7]); HX=np.array([2,5,8])
GZ=np.array([0,1,2,3,4,5]); HZ=np.array([6,7,8])
GY=np.array([0,1,3,4,8]); HY=np.array([2,5,6,7])
TRUTH=np.zeros((9,9,9),dtype=int)
for a,b,c in product(range(3),repeat=3):
    TRUTH[3*a+b,3*b+c,3*c+a]=1

def certify_partial(A,Y,C,t,support,fix):
    from sympy import Matrix
    M=np.einsum('ia,ic->aci',A,C).reshape(36,12)
    ns=Matrix(M.tolist()).nullspace()
    assert len(ns)==1 and not (M@t).any()
    assert all(t[x]==0 for x in fix)
    assert len(set(support)&set(fix))==0
    Y0=np.column_stack((Y,t))
    Q=np.zeros((12,3,9),dtype=object)
    Q[:,0,GX],Q[:,1,GY],Q[:,2,GZ]=A,Y0,C
    for k,i in enumerate(support):
        Q[i,0,HX[k]]=1;Q[i,2,HZ[k]]=Fraction(1,int(t[i]))
    # Q uses effective orbit weights; divide Y by two on paired representatives.
    B=Q.copy()
    for i in range(12):
        if i not in fix:B[i,1]=[Fraction(y,2) for y in B[i,1]]
    sgn=np.ones((3,9),dtype=int);sgn[0,HX]=sgn[1,HY]=sgn[2,HZ]=-1
    terms=[]
    for i in range(12):
        terms.append(B[i])
        if i not in fix:terms.append(B[i]*sgn)
    assert len(terms)==22
    allT=np.zeros((9,9,9),dtype=object)
    for a,y,c in terms:allT+=a[:,None,None]*y[None,:,None]*c[None,None,:]
    req0=allT[np.ix_(GX,GY,GZ)]-TRUTH[np.ix_(GX,GY,GZ)]
    req1=allT[np.ix_(HX,[8],HZ)]-TRUTH[np.ix_(HX,[8],HZ)]
    assert not req0.any() and not req1.any()
    return {'known_true_coefficients':len(req0.ravel())+len(req1.ravel()),'other_coefficient_residual_square':str(sum(x*x for x in (allT-TRUTH).ravel())),
          'coefficients':[[[str(e) for e in f] for f in q] for q in B]}

class Pilot:
    def __init__(self,A,Y,C,t,support,fixed):
        pair=[x for x in range(12) if x not in fixed]
        self.A,self.Y,self.C,self.t=A[pair],Y[pair],C[pair],t[pair]
        self.i=[pair.index(a) for a in support]
        self.b=np.vstack((TRUTH[np.ix_(GX,HY,HZ)].transpose(0,2,1).reshape(18,4),
                          TRUTH[np.ix_(HX,HY,GZ)].transpose(0,2,1).reshape(18,4)))
        self.targets=np.zeros((3,3,5));self.targets[:,:,4]=np.eye(3)
    def calc(self,z,save_coeff=False):
        P,Q=z[:30].reshape(10,3),z[30:60].reshape(10,3);YY=np.column_stack((self.Y+np.outer(self.t,z[60:]),self.t))
        V=np.vstack((np.einsum('ia,ic->aci',self.A,Q).reshape(18,10),np.einsum('ia,ic->aci',P,self.C).reshape(18,10)))
        W=np.linalg.lstsq(V,self.b,rcond=1e-10)[0]
        self.P,self.Q,self.YY,self.V,self.W=P,Q,YY,V,W
        self.R1=V@W-self.b
        self.R2=np.einsum('ia,ic,ib->acb',P,Q,YY)-self.targets
        if save_coeff:return P,Q,YY,W
        return np.hstack((self.R1.ravel(),self.R2.ravel()))
    def jac(self,z):
        self.calc(z)
        P,Q,YY,V,W,R=self.P,self.Q,self.YY,self.V,self.W,self.R1
        D=np.zeros((60,36,10));D0=np.zeros((64,3,3,5))
        for k,r in product(range(10),range(3)):
            D[3*k+r,18+r*6:18+(r+1)*6,k]=self.C[k]
            D[30+3*k+r,r:18:3,k]=self.A[k]
            D0[3*k+r,r]=np.outer(Q[k],YY[k])
            D0[30+3*k+r,:,r]=np.outer(P[k],YY[k])
        TT=np.einsum('i,ia,ic->ac',self.t,P,Q)
        for a in range(4):D0[60+a,:,:,a]=TT
        K=np.linalg.pinv(V,rcond=1e-10)
        D@W
        D1=D@W;D1-=V@(K@D1)+K.T@(D.transpose(0,2,1)@R)
        return np.vstack((np.vstack((D1.reshape(60,-1),np.zeros((4,D1[0].size)))).T,D0.reshape(64,-1).T))

def run(args):
    p=Path(args.out)
    names=sorted(glob.glob('../../../.local/ref/FastMatrixMultiplication/schemes/**/2x2x3_m11*.json',recursive=True))
    out=dict(sources=[],scope='partial exact only; no full 22')
    work=[]
    for path in names:
        A,Y,C,T=dense_source(path)
        res=dict(source=Path(path).name,sha256=hashlib.sha256(Path(path).read_bytes()).hexdigest(),circuits=[])
        for side,support,AA,YY,CC,t in all_circuits(A,Y,C):
            opts=[x for x in range(12) if x not in support]
            table=[]
            for fix in combinations(opts,2):
                block=certify_partial(AA,YY,CC,t,support,fix)
                table.append(dict(fixed=fix,known_true_coefficients=block['known_true_coefficients'],other_coefficient_residual_square=block['other_coefficient_residual_square']))
                work.append((len(out['sources']),len(res['circuits']),fix,AA,YY,CC,t,support))
            res['circuits'].append(dict(side=side,support=support,t=t.tolist(),cases=table,sample=block))
        out['sources'].append(res)
    p.write_text(json.dumps(out,indent=2));print('verified exact partial',len(work),flush=True)
    if not args.starts:return
    q=p.with_suffix('.pilot.json');history=[];best=float('inf')
    R=np.random.default_rng(args.seed);R.shuffle(work)
    for source,circuit,fix,A,Y,C,t,supp in work[:args.cases]:
        M=Pilot(A,Y,C,t,supp,fix)
        for start in range(args.starts):
            z=R.normal(scale=.5,size=64);z[60:]=0
            P,Q=z[:30].reshape(10,3),z[30:60].reshape(10,3)
            if start%4!=3:
                for k,i in enumerate(M.i):P[i]=np.eye(3)[k];Q[i]=np.eye(3)[k]/M.t[i]
            check=R.normal(size=64);check/=np.linalg.norm(check)
            eps=1e-6
            assert np.linalg.norm(M.jac(z)@check-(M.calc(z+eps*check)-M.calc(z-eps*check))/(2*eps))<1e-5
            z=least_squares(M.calc,z,jac=M.jac,max_nfev=args.gn,ftol=1e-12,gtol=1e-12,xtol=1e-12).x
            err=float(np.linalg.norm(M.calc(z)));P,Q,YY,W=M.calc(z,True)
            row=dict(source=source,circuit=circuit,fix=fix,start=start,error=err,max=float(max(np.max(np.abs(x)) for x in [P,Q,YY,W])),
                     mixed_rank=int(np.linalg.matrix_rank(M.V)))
            history.append(row)
            if err<best:
                best=err;print('best',row,flush=True)
                np.savez_compressed(p.with_suffix('.best.npz'),z=z,P=P,Q=Q,YY=YY,W=W,A=A,Y=Y,C=C,t=t,support=supp,fix=fix)
            q.write_text(json.dumps(dict(best=best,records=history,exact=False),indent=2))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--out',required=True);p.add_argument('--cases',type=int,default=128);p.add_argument('--starts',type=int,default=3)
    p.add_argument('--seed',type=int,default=67);p.add_argument('--gn',type=int,default=350)
    run(p.parse_args())
