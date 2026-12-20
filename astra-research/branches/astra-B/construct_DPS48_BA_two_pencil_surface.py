"""Exact independently transported A/B rational pencils, solve C by a bivariate fraction-free inverse."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
from itertools import product
from flint import fmpq,fmpq_poly,nmod_mat,fmpq_mpoly_ctx,fmpq_mat
from scout_DPS48_mixed_intertwiner import load
from scout_DPS48_transported_pair_mixing import compose
from replay_DPS48_fixed_leg_linear_lead import fq
from audit_DPS48_curve_pair_minors import prim
from scout_DPS48_F37_curve_arithmetic import ref
from construct_DPS48_two_parameter_surface import mat,vec
from slp_tools import tensor_ok
from audit_DPS48_surface_pair_minors import fmod,jpoly,mono,ctx,S,T
from install_E51_column_aggregate import normalize
from E35_odd_triangle_star_potential_materialize import verify
import json,time,sys

ZERO=ctx.constant(0)
def div(a,b):
    if not a:return ZERO
    q,r=divmod(a,b);assert not r
    return q
def transplant(a,j):
    return ctx.from_dict({((i,0)if j==0 else (0,i)):x for i,x in enumerate(a.coeffs())if x})
def solve(X,Y,ids):
    M=[X[i][:]+Y[i][:]for i in ids];n=48;m=16;order=list(range(n));den=ctx.constant(1)
    for k in range(n-1):
        cand=min(((M[i][j].total_degree(),len(M[i][j]),i,j)for i in range(k,n)for j in range(k,n)if M[i][j]),default=None)
        assert cand is not None
        _,__,a,b=cand
        if a!=k:M[a],M[k]=M[k],M[a]
        if b!=k:
            for R in M:R[b],R[k]=R[k],R[b]
            order[b],order[k]=order[k],order[b]
        pp=M[k][k]
        for i in range(k+1,n):
            q=M[i][k]
            for j in range(k+1,n+m):M[i][j]=div(pp*M[i][j]-q*M[k][j],den)
        den=pp
    D=M[-1][n-1];assert D
    X0=[[ZERO]*m for i in range(n)];Y0=[None]*n
    for i in range(n-1,-1,-1):
        for j in range(m):
            E=D*M[i][n+j]-sum((M[i][k]*X0[k][j]for k in range(i+1,n)if M[i][k]and X0[k][j]),ZERO)
            X0[i][j]=div(E,M[i][i])
        Y0[order[i]]=X0[i]
    for A,B in zip(X,Y,strict=True):
        for j,b in enumerate(B):
            if sum((a*c[j]for a,c in zip(A,Y0,strict=True)if a and c[j]),ZERO)!=D*b:return None
    d=D
    for R in Y0:
        for x in R:
            if x:d=d.gcd(x)
    return div(D,d),[[div(x,d)for x in R]for R in Y0]

def pp(R):
    m0=mat(R);I=fmpq_mat(16,16)
    for i in range(16):I[i,i]=1
    assert m0*m0==m0;return I,m0
def physical(A,B,C,s,t,j):
    M=[]
    for X,Y,Z in zip(A,B,C,strict=True):
        D=[normalize({i:w for i,w in enumerate(Q)if w})for Q in (X,Y,[Z[4*(i%4)+i//4]for i in range(16)])]
        M.append((D[0][0]*D[1][0]*D[2][0],tuple(tuple(X0)for k,X0 in D)))
    return verify((4,4,4),M,f'DPS201-B-Q-PAIR-PENCIL{j}-s{s.numerator}-d{s.denominator}-u{t.numerator}-d{t.denominator}',[set(),set(),set()])

def main():
    H=list(load());name,W=H[4]
    autos=json.loads(Path('DPS48-EXACT-AMBIENT-SYMMETRIES102.json').read_bytes());E=[q for q in autos if q.get('exact')]
    # Two distinct A-locked sparse curves matching the original conformance.
    D0=json.loads(Path('DPS48-TRANSPORTED-PAIR-MIXING.json').read_bytes());mark=set();O=[]
    P0=json.loads(Path('DPS48-F37-PROJECTOR-SURFACE-EXACT.json').read_bytes());L=set(json.loads(Path('DPS48-PARTIAL-PROJECTOR-CURVE-EXACT.json').read_bytes())['partial_slots']);P,Q=[[[fmpq(x)for x in R]for R in D]for D in P0['projectors']];tm=time.monotonic()
    P=mat([[str(x)for x in R]for R in P]);Q=mat([[str(x)for x in R]for R in Q])
    for K in D0:
        if max(K['pair_ranks'])>48:continue
        E0=tuple(K['tangent']);U0=tuple(str(-F(e))for e in E0)
        if E0 in mark or U0 in mark:continue
        mark.add(E0)
        Ea=next(q for q in E if q['candidate']==K['auto']);V=compose(W,Ea)
        a=[[transplant(f,0)for f in prim(R[0])]for R in W];b=[[transplant(f,1)for f in prim(R[1])]for R in V]
        X=[[u[i]*v[j]for u,v in zip(a,b,strict=True)]for i,j in product(range(16),repeat=2)]
        Y=[[int(i%4==j//4 and k==4*(i//4)+j%4)for k in range(16)]for i,j in product(range(16),repeat=2)]
        p=65521;M=nmod_mat([[fmod(f(0,0),p)for f in R]for R in X],p).transpose()
        R,r=M.rref();assert r==48
        ids=[next(j for j in range(256)if R[i,j])for i in range(48)]
        O0=solve(X,Y,ids);assert O0 is not None
        D,Z=O0
        # Coefficient identity on the common original 24-slot packet for this full two-parameter chart.
        D2=[];nz=0
        for c0 in range(16):
            H0=[[sum((a[r][i]*b[r][j]*Z[r][c0]for r in L if a[r][i] and b[r][j] and Z[r][c0]),ZERO)for j in range(16)]for i in range(16)]
            PX=[[sum((P[i,k]*H0[k][j]for k in range(16)if P[i,k] and H0[k][j]),ZERO)for j in range(16)]for i in range(16)]
            XQ=[[sum((Q[j,k]*H0[i][k]for k in range(16)if Q[j,k] and H0[i][k]),ZERO)for j in range(16)]for i in range(16)]
            PP=[[sum((Q[j,k]*PX[i][k]for k in range(16)if Q[j,k] and PX[i][k]),ZERO)for j in range(16)]for i in range(16)]
            D2.extend(len(PX[i][j]-XQ[i][j])+len(PX[i][j]-PP[i][j])for i,j in product(range(16),repeat=2))
            nz+=sum(len(f)for row in H0 for f in row)
        E1=dict(auto=K['auto'],quotient_ray=E0,selection=ids,denominator=jpoly(D),numerators=[[jpoly(f)for f in R]for R in Z],A=[[jpoly(f)for f in R]for R in a],B=[[jpoly(f)for f in R]for R in b],commutator_residual_nonzeros=sum(D2),partial_coefficient_nonzeros=nz,full_polynomial_identities=4096,commutator_polynomial_identities=8192)
        print('solved',K['auto'],D.degrees(),sum(D2),nz,'sec',time.monotonic()-tm,flush=True)
        assert not any(D2)
        U1=['-8','0','0','1','1','0','0','0','0','0'];U2=['0','0','1','0','1','0','0','0','0','0']
        assert mat([list(E0),U1,U2]).rank()==3
        E1.update(quotient_dim=3,quotient_rays=[E0,U1,U2],exact_third_parameter='apply (I+(v^-1-1)P) on A and (I+(v-1)Q) on B in the 24 prescribed slots, valid because both partial identities vanish coefficientwise',projector_ranks=[P.rank(),Q.rank()])

        M=[]
        for s,t,w in ((F(2,7),F(1,3),F(2)),(F(-1,4),F(-1,3),F(-1)),(F(1,4),F(1,4),F(1,2))):
            u,v=fmpq(s.numerator,s.denominator),fmpq(t.numerator,t.denominator)
            g=D(u,v)
            if not g:continue
            R0=[[tuple(F(str(f(u,v)/w))for f in V)for V in Q0]for Q0,w in zip((a,b,Z),(1,1,g),strict=True)]
            AA,BB,CC=R0;assert tensor_ok(AA,BB,list(zip(*CC,strict=True)))==[0,0,0]
            I=fmpq_mat(16,16)
            for i in range(16):I[i,i]=1
            X,Y=I+(fmpq(w.denominator,w.numerator)-1)*P,I+(fmpq(w.numerator,w.denominator)-1)*Q
            AA=[tuple(vec(X*mat([[a]for a in U])))if r in L else U for r,U in enumerate(AA)]
            BB=[tuple(vec(Y*mat([[a]for a in U])))if r in L else U for r,U in enumerate(BB)]
            assert tensor_ok(AA,BB,list(zip(*CC,strict=True)))==[0,0,0]
            Q1=physical(AA,BB,CC,s,t,f"{K['auto']}-v{w.numerator}-d{w.denominator}")
            M.append(dict(s=str(s),u=str(t),v=str(w),verification=Q1))
        E1['samples']=M;O.append(E1)
        Path('DPS48-BA-TWO-PENCIL-SURFACE-EXACT.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':main()
