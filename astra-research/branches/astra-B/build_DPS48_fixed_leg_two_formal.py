"""Full mixed two-variable jets in the fixed-A and fixed-B ambient DPS slices."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from flint import nmod_mat
import numpy as np
from scout_DPS48_mixed_intertwiner import load
from scout_DPS48_transported_pair_mixing import compose,d1
import json,time,sys

def run(p,maxdeg,fix):
    def fm(z):return z.numerator*pow(z.denominator,-1,p)%p
    def coeff(V):
        R=d1(V);return [np.array([fm(x)for x in R[768*a:768*(a+1)]],dtype=np.int64).reshape(48,16)for a in range(3)]
    def make(X,Y):return np.einsum('ri,rj->ijr',X,Y,dtype=np.int64,optimize=True).reshape(256,48)%p
    H=list(load());name,W=H[4]
    E={q['candidate']:q for q in json.loads(Path('DPS48-EXACT-AMBIENT-SYMMETRIES102.json').read_bytes())if q.get('exact')}
    A0=compose(W,E[8]);A1=compose(W,E[11]);B0=W;B1=compose(A1,E[8])
    pts=[(0,A0,A1),(1,B0,B1)];out=[];tm=time.monotonic()
    for f,S,T in pts:
        if f!=fix and fix<2:continue
        from scout_DPS48_F37_curve_arithmetic import ref
        g=1-f;A=np.asarray([[[fm(x)for x in U]for U in R]for R in ref],dtype=np.int64)
        F0,G,C=A[f],A[g],A[2];V=coeff(S);U=coeff(T)
        O=make(F0,C)
        R,k=nmod_mat(O.T.tolist(),p).rref();assert k==48
        co=[next(j for j in range(256)if R[i,j])for i in range(k)]
        rest=[i for i in range(256)if i not in co];I=np.array(nmod_mat(O[co].tolist(),p).inv().tolist(),dtype=np.int64)
        Q0=np.zeros((208,256),dtype=np.int64)
        Q0[np.arange(208),rest]=1
        Q0[:,co]=(-O[rest]@I)%p
        assert not np.any(Q0@O%p)
        T0=np.zeros((208,16,768),dtype=np.int64)
        for r,i in product(range(48),range(16)):
            T0[:,:,16*r+i]=np.outer(Q0[:,i::16]@F0[r]%p,G[r])%p
        J=T0.reshape(208*16,768)
        R,k=nmod_mat(J.tolist(),p).rref()
        piv=[next(j for j in range(768)if R[i,j])for i in range(k)]
        R,r=nmod_mat(J[:,piv].T.tolist(),p).rref();assert r==k
        rows=[next(j for j in range(208*16)if R[i,j])for i in range(k)]
        H=np.array(nmod_mat(J[rows][:,piv].tolist(),p).inv().tolist(),dtype=np.int64);J0=J[:,piv]
        B={(0,0):G,(1,0):V[g],(0,1):U[g]}
        C0={(0,0):C,(1,0):V[2],(0,1):U[2]}
        Z=np.zeros((48,16),dtype=np.int64)
        M={(0,0):O,(1,0):make(F0,V[2]),(0,1):make(F0,U[2])}
        data=[];err=None
        for n in range(2,maxdeg+1):
            for i in range(n+1):
                j=n-i;X=np.zeros((256,16),dtype=np.int64)
                for a,b in product(range(i+1),range(j+1)):
                    if a+b==0 or (a,b)==(i,j):continue
                    if (a,b) not in M:continue
                    X+=M[a,b]@B[i-a,j-b];X%=p
                r=-(Q0@X).ravel()%p
                y=H@r[rows]%p
                if np.any((J0@y-r)%p):
                    err=dict(monomial=(i,j),violations=int(np.count_nonzero((J0@y-r)%p)));break
                zz=np.zeros(768,dtype=np.int64);zz[piv]=y;zz=zz.reshape(48,16)
                if i==0 or j==0:
                    # In this free-normalized gauge all pure C coefficients
                    # after linear are zero, as prescribed by the input axes.
                    assert not np.any(zz)
                C0[i,j]=zz;M[i,j]=make(F0,zz);X=(X+M[i,j]@G)%p
                b=-(I@X[co])%p;assert not np.any((O@b+X)%p)
                B[i,j]=b
            print('fixed',f,'degree',n,'failure',err,'secs',time.monotonic()-tm,flush=True)
            if err:break
        O0=dict(fixed_leg=f,prime=p,rank=k,free=[i for i in range(768)if i not in piv],failure=err,through=(sum(err['monomial'])-1 if err else maxdeg),A_or_B=[[i,j,R.tolist()]for (i,j),R in B.items()],C=[[i,j,R.tolist()]for (i,j),R in C0.items()])
        out.append(O0);Path(f'DPS48-FIXED-LEG-TWO-FORMAL-{p}-d{maxdeg}-f{fix}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]))
