"""Tangent rigidity of algebraic 3l real-rank crown decompositions."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product,combinations_with_replacement
from flint import nmod_mat
from audit_E35_nested_cross_koszul import coeff
import json,time,sys

def fm(z,p):
    x=F(z);return x.numerator*pow(x.denominator,-1,p)%p
def root(C,p):
    c=fm(C,p);return next((r for r in range(p)if (r*r-c)%p==0),None)
def val(U,p,R):return (fm(U[0],p)+fm(U[1],p)*R)%p
def run():
    H=json.loads(Path('B-E35-CROWN-UNWEIGHTED-REAL-EXACT.json').read_bytes());O=[];tm=time.monotonic()
    for Z in H['cases'][:4]:
        l=Z['l'];k=Z['rank_upper'];d=2*l-1
        Y=[]
        for p in (65521,65519,65497,65393,32749,32719,16381,8191):
            R=root(Z['sqrt_parameter'],p)
            if R is None:continue
            F0=[[val(x,p,R)for i,x in enumerate(v)if i!=l-1]for w,v in Z['terms']]
            W=[val(w,p,R)for w,v in Z['terms']]
            T={ (i,j,k0):w for i,j,k0,w in coeff(l,0)[1]}
            assert all((sum(w*u[i]*u[j]*u[k0]for w,u in zip(W,F0,strict=True))-T.get((i,j,k0),0))%p==0 for i,j,k0 in product(range(d),repeat=3))
            J=[[0]*(3*k*d)for i in range(d**3)]
            S=[]
            for i,j,k0 in combinations_with_replacement(range(d),3):
                V=[0]*(k*d)
                for r,(w,u) in enumerate(zip(W,F0,strict=True)):
                    for a,b,c in ((i,j,k0),(j,i,k0),(k0,i,j)):
                        V[r*d+a]=(V[r*d+a]+w*u[b]*u[c])%p
                S.append(V)
            for i,j,k0 in product(range(d),repeat=3):
                V=J[(i*d+j)*d+k0]
                for r,(w,u) in enumerate(zip(W,F0,strict=True)):
                    V[r*d+i]=(u[j]*u[k0])%p
                    V[(k+r)*d+j]=(w*u[i]*u[k0])%p
                    V[(2*k+r)*d+k0]=(w*u[i]*u[j])%p
            a=nmod_mat(J,p).rank();b=nmod_mat(S,p).rank()
            R0=dict(l=l,p=p,field_root=R,rank_full=a,full_quotient_upper=k*(3*d-2)-a,rank_symmetric=b,symmetric_tangent_upper=k*d-b)
            print(R0,time.monotonic()-tm,flush=True);Y.append(R0)
            if len(Y)>=2:break
        O.extend(Y);Path('B-E35-CROWN-REAL-TANGENT-MODULAR.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':run()
