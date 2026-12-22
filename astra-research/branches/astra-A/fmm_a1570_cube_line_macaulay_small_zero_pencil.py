"""Look for a uniform geometric BR≥14 certificate on C+t L^3 via Macaulay pencil determinants."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from flint import nmod_mat,nmod_poly,fmpq_mat
from fmm_a1527_exact_completion_coordinates import exact

P=1009
x,y,z=sp.symbols('p q r')

def mac(f):
    degrees=14;md=7
    mon=[(i,j,degrees-i-j)for i in range(degrees+1)for j in range(degrees-i+1)];pos={m:i for i,m in enumerate(mon)}
    base=[(i,j,md-i-j)for i in range(md+1)for j in range(md-i+1)]
    D=[]
    for h in range(3):
        F=[]
        for t,q in f.terms():
            a=int(q)*t[h]
            if a:F.append((tuple(u-int(h==i)for i,u in enumerate(t)),a))
        for a,b,c in base:
            v=[0]*len(mon)
            for (i,j,k),q in F:v[pos[a+i,b+j,c+k]]=q
            D.append(v)
    return D

def piv(M):
    Q,r=M.rref()
    L=[]
    for i in range(r):
        L.append(next(j for j in range(M.ncols())if Q[i,j]))
    return L

def interp(A,B):
    r=A.nrows()
    values=[int((A+B*i).det())for i in range(r+1)]
    p=nmod_poly([],P);term=nmod_poly([1],P)
    for k in range(r+1):
        p+=term*values[0]
        if len(values)==1:break
        values=[(v-u)%P for u,v in zip(values,values[1:])]
        term=term*nmod_poly([(-k)%P,1],P)*pow(k+1,-1,P)
    return p

def main():
    H=exact();H.pop((9,9,9));R=[];a0,b0,c0=sp.symbols('p q r');rr=random.Random(74101)
    h=0;a,b=1,2;n=9;t=8;d=9
    M=[sp.Matrix(n,n,lambda i,j:H.get((k,i,j),0))for k in range(d)]
    L=sp.eye(9)[:,8];shift=L*L.T
    def mat(f):return sum((x*V for x,V in zip(f,M)),sp.zeros(n))
    common=None;good=[]
    for tr in range(18):
        f,u,v,w=[[rr.randint(-2,2)for _ in range(d)]for _ in range(4)]
        if tr not in (1,6):continue
        f[-1]=u[-1]=v[-1]=0;w[-1]=1
        N=mat(f)
        if not N.det():continue
        N0=N.inv();X,Y,Z=[mat(x)*N0 for x in (u,v,w)]
        E=shift*N0
        C=X*Y-Y*X;D=Y*Z-Z*Y;F=Z*X-X*Z
        u1=Y*E-E*Y;v1=E*X-X*E
        for sign in (1,):
            A=C+D+F+sign*(u1+v1)
            cols=A.rref()[1];rows=A[:,list(cols)].T.rref()[1]
            if len(cols)<8:continue
            coR=list(rows[:8]);coC=list(cols[:8])
            G=(a0*C+b0*D+c0*F).extract(coR,coC)
            E0=(b0*u1+c0*v1).extract(coR,coC)
            assert not G.det(method='domain-ge')
            g1=(G+E0).det(method='domain-ge');g2=(G-E0).det(method='domain-ge')
            p1=sp.Poly((g1-g2)/2,a0,b0,c0,domain=sp.QQ);p2=sp.Poly((g1+g2)/2,a0,b0,c0,domain=sp.QQ)
            den=sp.ilcm(*(v.q for v in [*p1.coeffs(),*p2.coeffs()]))
            p1=sp.Poly(den*p1.as_expr(),a0,b0,c0,domain=sp.ZZ);p2=sp.Poly(den*p2.as_expr(),a0,b0,c0,domain=sp.ZZ)
            A,B=mac(p1),mac(p2);r=nmod_mat(A,P);s=nmod_mat(B,P)
            for tt in (1,2,3):
                K=r+s*tt;J=piv(K)
                if len(J)<105:continue
                J=J[:105];I=piv(nmod_mat([[int(K[i,j])for i in range(K.nrows())]for j in J],P))
                assert len(I)==105
                A0=[[A[i][j]for j in J]for i in I];B0=[[B[i][j]for j in J]for i in I]
                f0=interp(nmod_mat(A0,P),nmod_mat(B0,P));Bq=fmpq_mat(B0);bound=Bq.rank()
                if f0.degree()<bound:
                    Bsp=sp.Matrix(B0);Asp=sp.Matrix(A0);base=bound
                    Q0=sp.Matrix.hstack(*Bsp.nullspace());L0=sp.Matrix.hstack(*Bsp.T.nullspace()).T
                    S0=L0*Asp*Q0;qrank=S0.rank()
                    bound-=105-base-qrank
                    if f0.degree()<bound:
                        Q1=sp.Matrix.hstack(*S0.nullspace());L1=sp.Matrix.hstack(*S0.T.nullspace()).T
                        cc=Bsp.rref()[1];ii=Bsp[:,list(cc)].T.rref()[1]
                        target=Asp*Q0*Q1
                        z=Bsp.extract(ii,cc).inv(method='DM')*target[list(ii),:]
                        R0=sp.zeros(105,z.cols)
                        for j,i0 in enumerate(cc):R0[i0,:]=z[j,:]
                        assert Bsp*R0==target
                        Sr=L1*L0*Asp*R0
                        bound-=Q1.cols-Sr.rank()
                rec=dict(tr=tr,det=str(N.det()),f=f,u=u,v=v,w=w,minor_rows=coR,minor_cols=coC,
                    mac_rows=I,mac_cols=J,coeffs=list(map(int,f0.coeffs())),degree=f0.degree(),rank_B=bound,ord_A_bound=105-fmpq_mat(A0).rank())
                R.append(rec);print(tr,tt,'degree',f0.degree(),'bound',bound,'ord bound',rec['ord_A_bound'],'observed',next((i for i,c in enumerate(f0.coeffs())if c),None),flush=True)
                if f0.degree()==bound and f0.degree()>0:good.append(tr)
                common=f0*pow(int(f0[f0.degree()]),-1,P) if common is None else common.gcd(f0)
                print('gcd degree',common.degree(), 'coeffs',list(map(int,common.coeffs())) if common.degree()<10 else [],flush=True)
                if tt>=1:break
        if good and common.degree()<=0:break
    with Path('FMM-A1570-pure-L-cube-Macaulay-local-timezero-result.json').open('x')as file:json.dump(dict(prime=P,records=R,leading_cert=good,gcd=[] if common is None else list(map(int,common.coeffs()))),file,indent=2)
if __name__=='__main__':main()
