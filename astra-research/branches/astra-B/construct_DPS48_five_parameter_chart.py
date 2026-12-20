"""Combine independent A- and B-pencils with the partial projector: five exact parameters."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from flint import fmpq,fmpq_poly,nmod_mat,fmpq_mpoly_ctx,fmpq_mat
from scout_DPS48_F37_curve_arithmetic import ref
from audit_DPS48_surface_pair_minors import fmod
from scout_DPS48_four_and_five_params import target
from construct_DPS48_two_parameter_surface import mat,vec
import construct_DPS48_BA_two_pencil_surface as core
from slp_tools import tensor_ok
import json,time,sys

ctx=fmpq_mpoly_ctx.get(('s','t','u','w'));ZERO=ctx.constant(0)
def mp(Z,k):
    return ctx.from_dict({((i,j,0,0)if k==0 else (0,0,i,j)):fmpq(w)for i,j,w in Z})
def jpoly(P):return [[*map(int,ex),str(c)]for ex,c in P.to_dict().items()]
def normalize(A,k):
    X=[]
    for Q,G in zip(A,ref[k],strict=True):
        g=None
        for f in Q:
            if f:g=f if g is None else g.gcd(f)
        V=[f//g if f else f for f in Q]
        h=next(i for i,v in enumerate(G)if v)
        v=G[h];sc=fmpq(v.numerator,v.denominator)/V[h](0,0,0,0)
        V=[f*sc for f in V]
        assert all(V[i](0,0,0,0)==fmpq(v.numerator,v.denominator)for i,v in enumerate(G))
        X.append(V)
    return X
def interpolate_C(X,Y,co,degree):
    x=[fmpq(0),fmpq(1,5),fmpq(-1,5),fmpq(1,7),fmpq(-1,7),fmpq(1,9)][:degree+1]
    d=len(x);assert d==degree+1
    V=fmpq_mat([[q**i for i in range(d)]for q in x]).inv()
    Y0=fmpq_mat([Y[i]for i in co]);p=65521
    grid=list(product(range(d),repeat=4));Wv=[];start=time.monotonic()
    P=[i for i in range(4)]
    D=ctx.constant(1)
    for u in ctx.gens():D=D*(1-64*u*u)
    for g in grid:
        pts=[x[i]for i in g]
        R=fmpq_mat([[f(*pts)for f in X[j]]for j in co]);v=D(*pts)
        if not R.det():
            M=nmod_mat([[fmod(f(*pts),p)for f in A]for A in X],p).transpose()
            Q,k=M.rref();assert k==48
            new=[next(j for j in range(256)if Q[i,j])for i in range(48)]
            R=fmpq_mat([[f(*pts)for f in X[j]]for j in new]);Y1=fmpq_mat([Y[i]for i in new])
        else:Y1=Y0
        Wv.append(tuple((R.solve(Y1)*v).entries()))
    M=fmpq_mat(len(grid),768,[v for R in Wv for v in R])
    for h in range(4):
        # Apply the small Vandermonde inverse in this tensor index only.
        T=fmpq_mat(len(grid),768)
        gid={g:i for i,g in enumerate(grid)}
        for w in product(range(d),repeat=3):
            ids=[gid[(*w[:h],i,*w[h:])]for i in range(d)]
            U=fmpq_mat([[M[r,k]for k in range(768)]for r in ids])
            Q=V*U
            for j,r in enumerate(ids):
                for k in range(768):T[r,k]=Q[j,k]
        M=T
    N=[ctx.from_dict({g:M[i,k]for i,g in enumerate(grid)if M[i,k]})for k in range(768)]
    Y1=[N[16*r:16*(r+1)]for r in range(48)];print('degree',degree,'sampled and interpolated',len(grid),'secs',time.monotonic()-start,flush=True)
    for i,(A,B) in enumerate(zip(X,Y,strict=True)):
        for j,b in enumerate(B):
            if sum((a*c[j]for a,c in zip(A,Y1,strict=True)if a and c[j]),ZERO)!=D*b:
                print('interpolation failed at',i,j,flush=True);return None
    return D,Y1

def main():
    H=json.loads(Path('DPS48-FIXED-LEG-TWO-PARAM-EXACT.json').read_bytes());p=65521;tt=time.monotonic()
    V=[normalize([[mp(U,k)for U in R]for R in H[1-k]['moving_numerator']],k)for k in range(2)]
    A,B=V
    X=[[a[i]*b[j]for a,b in zip(A,B,strict=True)]for i,j in product(range(16),repeat=2)]
    Y=target(0,1,2)
    M=nmod_mat([[fmod(f(0,0,0,0),p)for f in R]for R in X],p).transpose()
    R,k=M.rref();assert k==48
    co=[next(j for j in range(256)if R[i,j])for i in range(48)]
    core.ZERO=ZERO;core.ctx=ctx
    U=interpolate_C(X,Y,co,int(sys.argv[1])) if len(sys.argv)>1 else core.solve(X,Y,co)
    assert U is not None
    D,C=U;c0=D(0,0,0,0);D=D/c0;C=[[u/c0 for u in R]for R in C]
    print('four dimensional span exact',D.degrees(),len(D),time.monotonic()-tt,flush=True)
    F=json.loads(Path('DPS48-F37-PROJECTOR-SURFACE-EXACT.json').read_bytes());L=set(json.loads(Path('DPS48-PARTIAL-PROJECTOR-CURVE-EXACT.json').read_bytes())['partial_slots']);P,Q=[mat(X)for X in F['projectors']]
    counts=0;bad=0;checks=[]
    for k in range(16):
        H0=[[sum((A[r][i]*B[r][j]*C[r][k]for r in L if A[r][i] and B[r][j]and C[r][k]),ZERO)for j in range(16)]for i in range(16)]
        PA=[[sum((P[i,k0]*H0[k0][j]for k0 in range(16)if P[i,k0]and H0[k0][j]),ZERO)for j in range(16)]for i in range(16)]
        QB=[[sum((H0[i][k0]*Q[j,k0]for k0 in range(16)if Q[j,k0]and H0[i][k0]),ZERO)for j in range(16)]for i in range(16)]
        PQ=[[sum((PA[i][k0]*Q[j,k0]for k0 in range(16)if Q[j,k0]and PA[i][k0]),ZERO)for j in range(16)]for i in range(16)]
        c=sum(len(PA[i][j]-QB[i][j])+len(PA[i][j]-PQ[i][j])for i,j in product(range(16),repeat=2));bad+=c
        counts+=sum(len(f)for R in H0 for f in R);checks.append(c)
    ray=json.loads(Path('DPS48-FOUR-AND-FIVE-PARAM-SCOUT.json').read_bytes())['rays']
    W0=[ray[i]for i in (0,1,2,3)];assert mat(W0).rank()==4
    W0.append([0,0,1,0,1,0,0,0,0,0]);assert mat(W0).rank()==5
    print('projector checks: residual',bad,'partial coefficients',counts,flush=True)
    I=fmpq_mat(16,16)
    for i in range(16):I[i,i]=1
    E=dict(dimension=4+int(bad==0),quotient_directions=W0 if bad==0 else W0[:4],pivot_rows=co,denominator=jpoly(D),numerators=[[[*map(jpoly,R)]for R in X]for X in (A,B,C)],commutation_checked=8192,commutation_failures_by_C_coordinate=checks,brent_polynomial_identities=4096,projector_ranks=[P.rank(),Q.rank()],samples=[])
    Path('DPS48-FIVE-PARAMETER-CHART-EXACT.json').write_text(json.dumps(E,separators=(',',':'))+'\n')
    def F0(x):return Fraction(int(x.numerator),int(x.denominator))
    for ss in ((Fq(2,7),Fq(1,3),Fq(-1,4),Fq(-1,3),Fq(2)),(Fq(1,4),Fq(-1,4),Fq(2,7),Fq(3,5),Fq(-1)),(Fq(3,7),Fq(1,3),Fq(2,7),Fq(-1,3),Fq(1,2))):
        x=[fmpq(v.numerator,v.denominator)for v in ss[:4]];z=D(*x);Rt=[[tuple(F0(f(*x)/d)for f in R)for R in W]for W,d in zip((A,B,C),(1,1,z),strict=True)]
        if not bad:
            v=ss[4];V0=I+(fmpq(v.denominator,v.numerator)-1)*P;V1=I+(fmpq(v.numerator,v.denominator)-1)*Q
            for k,Vv in enumerate((V0,V1)):
                Rt[k]=[tuple(vec(Vv*mat([[a]for a in U])))if r in L else U for r,U in enumerate(Rt[k])]
        assert tensor_ok(Rt[0],Rt[1],list(zip(*Rt[2],strict=True)))==[0,0,0]
        M=core.physical(*Rt,ss[0],ss[1],f"FIVE-u{ss[2].numerator}-d{ss[2].denominator}-w{ss[3].numerator}-d{ss[3].denominator}-v{ss[4].numerator}-d{ss[4].denominator}")
        E['samples'].append(dict(parameters=list(map(str,ss)),archive=M))
    Path('DPS48-FIVE-PARAMETER-CHART-EXACT.json').write_text(json.dumps(E,separators=(',',':'))+'\n')
Fq=F
Fraction=F
if __name__=='__main__':main()
