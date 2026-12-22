from pathlib import Path
import sys,json
sys.dont_write_bytecode=True
branch=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(branch/'f340-replay'))
from exact_pencil_utils import *

def template(k,l,J,u):
    d=len(J);D=k+l+d+1
    A=Z(D,D);B=Z(D,D)
    for i in range(k):
        A[i][i]=Q(1);B[i][i+1]=Q(1)
    for i in range(d):
        for j in range(d):
            A[k+i][k+1+j]=Q(i==j);B[k+i][k+1+j]=J[i][j]
    for i in range(l):
        A[k+d+i][k+1+d+i]=Q(1);B[k+d+i+1][k+1+d+i]=Q(1)
    baseA=[row.copy()for row in A];baseB=[row.copy()for row in B]
    for i,x in enumerate(u):B[k+i][0]=x
    # One C variable per monomial of degree k+l+1 and all v variables.
    ids=[]
    for h in range(k+l+2):
        j=min(k,min(h,k+l));i=min(h,k+l)-j
        ids.append((0 if h==k+l+1 else 1,k+d+i,j))
    ids.extend((1,k+d,k+1+j)for j in range(d))
    assert len(set(ids))==D+1
    # D+1 interpolation points determine a monic degree-D determinant.
    zs=[Q(j) for j in range(D+1)]
    eig=[Q(i+1) for i in range(D)]
    def val(aa,bb,z):return det(add(scale(aa,z),bb))
    t0=[val(A,B,z)for z in zs]
    assert not any(t0)
    cols=[]
    for loc,i,j in ids:
        X=[r.copy()for r in A];Y=[r.copy()for r in B]
        (X if loc==0 else Y)[i][j]+=1
        cols.append([val(X,Y,z)for z in zs])
    def p(z):
        f=Q(1)
        for e in eig:f*=z+e
        return f
    coeff=mv(inv(tr(cols)),[p(z)for z in zs])
    for (loc,i,j),c in zip(ids,coeff):
        (A if loc==0 else B)[i][j]+=c
    test_z=[Q(j)for j in range(-D-2,D+5)]
    for z in test_z:assert val(A,B,z)==p(z)
    assert det(A)==1
    K=mm(B,inv(A));Ws=[]
    for e in eig:
        fam=solve(add(K,scale(eye(D),e),-1))[1]
        assert len(fam)==1;Ws.append(fam[0])
    W=tr(Ws);WiA=mm(inv(W),A)
    assert mm(W,WiA)==A and mm(mm(W,diag(eig)),WiA)==B
    return baseA,baseB,A,B,W,WiA,eig,test_z

def check(label,k,l,J,u):
    baseA,baseB,A,B,W,WiA,eig,zs=template(k,l,J,u)
    d=len(J);D=len(A)
    out=[]
    for t in (Q(1,8),Q(1,64)):
        scaleO=[Q(1)]*k+[t]*d+[t*t]*(l+1)
        scaleI=[Q(1)]*(k+1)+[1/t]*d+[1/(t*t)]*l
        O=diag(scaleO); V=diag(scaleI)
        O1=mm(O,W);V1=mm(WiA,V)
        T0=mm(O1,V1);T1=mm(mm(O1,diag(eig)),V1)
        assert T0==mm(mm(O,A),V) and T1==mm(mm(O,B),V)
        assert T0!=baseA or T1!=baseB
        err=norm2(add(T0,baseA,-1))+norm2(add(T1,baseB,-1))
        assert err<t*t*(D+1)**(3*D)
        amp=max(sq([rr[j]for rr in O1])*sq(V1[j])*(1+eig[j]**2) for j in range(D))
        assert amp*t**4<(D+1)**(6*D)
        test=0;worst=Q(0)
        sr=list(range(k))+list(range(k+d,D))
        sc=list(range(k+1))+list(range(k+1+d,D))
        rr=list(range(k,k+d));rc=list(range(k+1,k+1+d))
        for z in zs:
            F0=add(scale(T0,z),T1);df=det(F0)
            R=sub(F0,rr,rc);dr=det(R)
            if not df or not dr:continue
            Sv=sub(F0,sr,sc);Ef=sub(F0,sr,rc);Fe=sub(F0,rr,sc)
            shift=mm(mm(Ef,inv(R)),Fe)
            Se=add(Sv,shift,-1)
            assert det(Sv)/det(Se)==det(add(eye(len(Sv)),mm(inv(Se),shift)))
            full=inv(F0);assert inv(Se)==sub(full,sc,sr)
            dsgn=(-1)**d # moving regular rows/columns to the end differ by d
            assert dsgn*det(Se)*dr==df
            ratio=abs(det(add(eye(len(Sv)),mm(inv(Se),shift)))-1)
            worst=max(worst,ratio)
            test+=1
        assert test>=D+1
        out.append(dict(label=label,k=k,l=l,d=d,count=D,scale=str(t),
                        coefficients=2*D*D,determinants=len(zs),schur_checks=test,
                        bias2_scale=float(err/(t*t)),amp2_s4=float(amp*t**4),
                        observed_ratio=float(worst)))
    return out

rot=[[Q(0),Q(-1)],[Q(1),Q(0)]]
cyc=[[Q(0),Q(0),Q(1)],[Q(1),Q(0),Q(0)],[Q(0),Q(1),Q(0)]]
rot4=blockdiag([rot,rot])
rot4[0][2]=rot4[1][3]=Q(1)
multi=blockdiag([cyc,jordan(2,7)])
ux=[Q(1),Q(0),Q(0),Q(0),Q(1)]
spec=[('rotation',1,1,rot,ei(2,0)),('literal-permutation-cycle',1,2,cyc,ei(3,0)),
      ('defective-nonreal-pair',3,2,rot4,ei(4,2)),('distinct-primary-factors',2,1,multi,ux)]
rs=sum((check(*t)for t in spec),[])
ans=dict(status='PASS',cases=rs,coefficients=sum(x['coefficients']for x in rs),
         determinants=sum(x['determinants']for x in rs),schur_checks=sum(x['schur_checks']for x in rs))
Path(__file__).with_name('result.json').write_text(json.dumps(ans,indent=2)+'\n')
print(json.dumps({k:v for k,v in ans.items()if k!='cases'}))
