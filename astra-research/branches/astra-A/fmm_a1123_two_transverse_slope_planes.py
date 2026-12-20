"""Find a transverse Segre point in the one missing slice direction beyond a tight bank flat."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--ax',type=int,default=1);p.add_argument('--offset',type=int,default=0);p.add_argument('--trials',type=int,default=480);p.add_argument('--tag',required=True);p.add_argument('--start',type=int,default=0);p.add_argument('--end',type=int,default=120);a=p.parse_args();a.limit=1
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a962_joint_same_axis_group_contacts.py').read_text();exec(s[s.index("s=Path('fmm_a951"):s.index('E=json.load')])
raw0=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text()
exec(raw0[raw0.index('def expand('):raw0.index('def compact(')].replace('def expand(', 'def expand_phys('))
s=Path('fmm_a993_widthsix_joined_affine_deformations.py').read_text()
exec(s[s.index('def lift20('):s.index('def iprim(')].replace('FMM-A993-Q-full','FMM-A1123-Q-full'))
Z=json.load(open(f'FMM-A1111-expanded-cross-packet-bank-{a.ax}.json'));h=Z['helpers'];S=I+h;T=tuple(prim(q)for q in compact(S))
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def record(M):return [[str(x)for x in r]for r in M.tolist()]
def st(M,n):return sp.Matrix.hstack(*M)if M else sp.zeros(n,0)
def meet(U,V):
    A=st(V.T.nullspace(),V.rows).T*U
    return U*st(A.nullspace(),A.cols)
X,Y=map(read,(Z['bank_coordinates'],Z['target_coordinates']))
B=Z['bank'];u,v=[k for k in range(3)if k!=a.ax];du,dv=len(T[0][u]),len(T[0][v])
P=st([(vec(x)*vec(y).T).reshape(du*dv,1)for x,y in B],du*dv)
atlas=json.load(open(f'FMM-A1122-near-affine-transverse-flats-{a.ax}.json'))['candidates']
def fibre(candidate,index):
    J=candidate['bank_indices'];r=candidate['rank']
    H=P[:,J];j0=list(H.rref()[1]);J=[J[i]for i in j0];assert len(J)==r
    H=P[:,J];Y0=sum(((vec(q[u])*vec(q[v]).T).reshape(du*dv,1)*vec(q[a.ax]).T*sp.Rational(q[3])for q in T),sp.zeros(du*dv,len(T[0][a.ax])))
    assert H.row_join(Y0).rank()>=r+1
    C=read(candidate['missing_slice']);assert H.row_join(C.reshape(du*dv,1)).rank()==r+1;L=H.row_join(C.reshape(du*dv,1))
    A,B0=st([vec(B[j][0])for j in J],du),st([vec(B[j][1])for j in J],dv)
    UU,VV=sp.eye(du),sp.eye(dv);counts=collections.Counter();proof=None;cert=[]
    def both(U,V,ids):
        nonlocal UU,VV
        M=U*C*V.T;r0=M.rank();counts['two_axis']+=1
        if r0>1:return dict(kind='rank-two-projected-missing-slice',left=record(U),right=record(V),rank=r0,split=ids)
        if r0==0:return None
        K=st(M.columnspace(),M.rows);N=st(M.T.columnspace(),M.cols)
        C1=st(K.T.nullspace(),K.rows).T*U*UU
        C2=st(N.T.nullspace(),N.rows).T*V*VV
        U1=UU*st(C1.nullspace(),UU.cols);V1=VV*st(C2.nullspace(),VV.cols)
        if U1.cols<UU.cols or V1.cols<VV.cols:
            UU,VV=U1,V1;cert.append(dict(kind='paired-confinement',left=record(U),right=record(V),split=ids,dimensions=[UU.cols,VV.cols]))
        if not UU.cols or not VV.cols:return dict(kind='one-factor-vanishes')
        return None
    def one(M,k,ids):
        nonlocal UU,VV
        P=A if k==0 else B0;Q0=B0 if k==0 else A;C0=C if k==0 else C.T
        z=[j for j in range(P.cols)if any(M*P[:,j])]
        R=Q0[:,z];R=st(R.columnspace(),R.rows)
        for f in M.tolist():
            rhs=(sp.Matrix([f])*C0).T
            if R.row_join(rhs).rank()==R.cols:continue
            counts['one_axis_nonzero']+=1
            if k==0:
                V1=meet(VV,R.row_join(rhs))
                if V1.cols<VV.cols:VV=V1;cert.append(dict(kind='single-confinement',axis=k,f=record(sp.Matrix([f])),active=z,dimensions=[UU.cols,VV.cols]))
            else:
                U1=meet(UU,R.row_join(rhs))
                if U1.cols<UU.cols:UU=U1;cert.append(dict(kind='single-confinement',axis=k,f=record(sp.Matrix([f])),active=z,dimensions=[UU.cols,VV.cols]))
            if not UU.cols or not VV.cols:return dict(kind='one-factor-vanishes')
        return None
    print('FIBRE',h,r,du,dv,J,flush=True)
    for t in range(a.trials):
        if time.monotonic()>deadline:break
        j=tuple(sorted(rng.sample(range(r),rng.choice((9,10,11,12,13)))));l=tuple(x for x in range(r)if x not in j)
        U=st(A[:,j].T.nullspace(),du).T;V=st(B0[:,l].T.nullspace(),dv).T
        if U.rows and V.rows:proof=both(U,V,list(j))
        if proof:break
        if t<142:
          for k0,P0 in enumerate((A,B0)):
            K=tuple(sorted(rng.sample(range(r),max(0,P0.rows-rng.choice((1,2,3))))))
            U0=st(P0[:,K].T.nullspace(),P0.rows).T
            if U0.rows:proof=one(U0,k0,list(K))
            if proof:break
        if proof or UU.cols*VV.cols<=12:break
    winner=None;dim=None;W1=None
    if proof is None:
        X=sp.kronecker_product(UU,VV);Q0=st(L.T.nullspace(),L.rows).T*X
        X=X*st(Q0.nullspace(),Q0.cols);dim=X.cols
        assert L.row_join(X).rank()==L.cols
        B1=L.gauss_jordan_solve(X)[0] if dim else sp.zeros(L.cols,0)
        g=list(B1[-1,:]);counts['affine_section_dimension']=dim-1
        if not any(g):proof=dict(kind='no-transverse-linear-section',dimensions=[UU.cols,VV.cols],intersection=dim)
        else:
            z=next(i for i in range(len(g))if g[i]);K0=X[:,z]/g[z];E0=X*st(sp.Matrix([g]).nullspace(),len(g))
            Ec=[E0[:,j].reshape(du,dv)for j in range(E0.cols)];C0=K0.reshape(du,dv)
            def as_sol(a0):
                nonlocal W1
                if a0.rank()==1:W1=a0
            if UU.cols==1 or VV.cols==1 or not Ec:as_sol(C0)
            elif len(Ec)==1:
                t=sp.symbols('t');M=C0+t*Ec[0];g0=None
                for i,j in itertools.combinations(range(du),2):
                  for k,l in itertools.combinations(range(dv),2):
                    z=sp.Poly(M[i,k]*M[j,l]-M[i,l]*M[j,k],t)
                    if z.is_zero:continue
                    g0=z if g0 is None else sp.gcd(g0,z)
                    if g0.degree()==0:break
                  if g0 is not None and g0.degree()==0:break
                if g0 is None:as_sol(C0)
                else:
                    roots=sp.roots(g0);counts['polynomial_degree']=g0.degree()
                    for r in roots:
                        if r.is_Rational:as_sol(M.subs(t,r))
                        if W1 is not None:break
                    if W1 is None:proof=dict(kind='no-rational-pencil-point',gcd=str(g0.as_expr()),dimensions=[UU.cols,VV.cols])
            elif len(Ec)==2:
                x,y=sp.symbols('x y');M=C0+x*Ec[0]+y*Ec[1];ps=[]
                for i,j in itertools.combinations(range(du),2):
                  for k,l in itertools.combinations(range(dv),2):
                    z=sp.Poly(M[i,k]*M[j,l]-M[i,l]*M[j,k],x,y)
                    if not z.is_zero:ps.append(z.monic().as_expr())
                p=sp.groebner(list(dict.fromkeys(ps)),x,y,domain=sp.QQ)
                if p==[1] or list(p)==[1]:proof=dict(kind='constant-ideal',dimensions=[UU.cols,VV.cols])
                elif p.is_zero_dimensional:
                    for t in sp.solve_poly_system(list(p),x,y):
                        if all(z.is_Rational for z in t):as_sol(M.subs({x:t[0],y:t[1]}))
                        if W1 is not None:break
                    if W1 is None:proof=dict(kind='no-rational-affine-ideal-point',basis=[str(z)for z in p])
            if W1 is not None:
                i,j=next((i,j)for i in range(du)for j in range(dv)if W1[i,j]);u1=W1[:,j];v1=W1[i,:].T/W1[i,j]
                assert u1*v1.T==W1 and H.row_join(W1.reshape(du*dv,1)).rank()==len(J)+1
                winner=[record(u1),record(v1)]
    out=dict(index=index,helpers=h,axis=a.ax,flat_bank_indices=J,missing_slice=record(C),counts=dict(counts),spaces=list(map(record,[UU,VV])),
             intersection=dim,confinement_certificates=cert,proof=proof,witness=winner)
    return out
def run(candidate,index):
    J=candidate['bank_indices'];r=candidate['rank'];assert r==18
    C0,C1=map(read,(candidate['missing_slice'],candidate['second_missing_slice']))
    A=st([vec(B[j][0])for j in J],du);D=st([vec(B[j][1])for j in J],dv)
    HH=P[:,J];assert HH.rank()==r
    L=HH.row_join(C0.reshape(du*dv,1)).row_join(C1.reshape(du*dv,1))
    assert L.rank()==r+2
    x=sp.symbols('s');g0=None;inf=True;samples=[];tries=0;reason=None
    for _ in range(a.trials):
        if time.monotonic()>deadline:break
        j=tuple(sorted(rng.sample(range(r),rng.choice((8,9,10,11,12)))));l=tuple(x for x in range(r)if x not in j)
        U=st(A[:,j].T.nullspace(),du).T;V=st(D[:,l].T.nullspace(),dv).T
        if not U.rows or not V.rows:continue
        M,N=U*C0*V.T,U*C1*V.T;tries+=1
        g1=g0;inf0=inf
        for i,k in itertools.combinations(range(M.rows),2):
          for j0,l0 in itertools.combinations(range(M.cols),2):
            a0=M[i,j0]*M[k,l0]-M[i,l0]*M[k,j0]
            a1=M[i,j0]*N[k,l0]+N[i,j0]*M[k,l0]-M[i,l0]*N[k,j0]-N[i,l0]*M[k,j0]
            a2=N[i,j0]*N[k,l0]-N[i,l0]*N[k,j0]
            if a2:inf=False
            if not (a0 or a1 or a2):continue
            pp=sp.Poly(a0+a1*x+a2*x*x,x)
            g0=pp.monic() if g0 is None else sp.gcd(g0,pp).monic()
            if g0.degree()==0 and not inf:break
          if g0 is not None and g0.degree()==0 and not inf:break
        if inf!=inf0 or g0!=g1:
            samples.append(dict(split=list(j),left=record(U),right=record(V),gcd=None if g0 is None else str(g0.as_expr()),infinity=inf))
        if g0 is not None and g0.degree()+int(inf)<=1:
            reason='at-most-one-complex-slope';break
        if g0 is not None and g0.degree()==2 and not inf:
            roots=sp.roots(g0)
            if len(roots)<=1:reason='at-most-one-complex-slope';break
    results=[];winner=None;roots=[]
    if not reason and g0 is not None:
        roots=[q for q in sp.roots(g0)if q.is_Rational]+([None]if inf else [])
        if len(roots)<2:reason='at-most-one-rational-slope'
        else:
            for t in roots:
                if time.monotonic()>deadline:break
                e=dict(candidate);e['missing_slice']=record(C1 if t is None else C0+t*C1)
                z=fibre(e,index);z['slope']=None if t is None else str(t);results.append(z)
            hits=[z for z in results if z['witness']is not None]
            missing=[z for z in results if z['proof']is not None]
            if len(hits)>=2:
                Y0=sum(((vec(q[u])*vec(q[v]).T).reshape(du*dv,1)*vec(q[a.ax]).T*sp.Rational(q[3])for q in T),sp.zeros(du*dv,len(T[0][a.ax])))
                ZZ=[(read(w['witness'][0]),read(w['witness'][1]))for w in hits[:2]]
                A0=HH.row_join(st([(x*y.T).reshape(du*dv,1)for x,y in ZZ],HH.rows))
                assert A0.rank()==20 and A0.row_join(Y0).rank()==20
                M=A0.gauss_jordan_solve(Y0)[0];rr=[]
                PP=[B[j]for j in J]+ZZ
                for i,(x,y) in enumerate(PP):
                    if not any(M[i,:]):continue
                    o=[None]*3;o[u]=x;o[v]=y;o[a.ax]=bt(M[i,:]);rr.append(prim(o))
                assert expand(rr)==expand(T);winner=lift20(rr,S,f'two-transverse-{a.ax}-{index}')
            if missing and len(roots)==2:reason='one-of-two-slopes-has-no-rational-point'
    z=dict(index=index,helpers=h,axis=a.ax,bank=J,missing0=record(C0),missing1=record(C1),tries=tries,certificate=samples,
           gcd=None if g0 is None else str(g0.as_expr()),infinity=inf,reason=reason,rational_roots=[None if t is None else str(t)for t in roots],
           fibres=results,witness=winner)
    print(index,tries,z['gcd'],inf,reason,z['rational_roots'],winner,flush=True)
    return z
out=[]
for index in range(a.start,min(len(atlas),a.end)):
    if time.monotonic()>deadline:break
    z=run(atlas[index],index);out.append(z)
    if z['witness']:break
with Path(f'FMM-A1123-two-transverse-slope-planes-{a.ax}-{a.tag}.json').open('x')as file:json.dump(out,file,separators=(',',':'));file.write(chr(10))
print('TOTAL',len(out),sum(bool(z['reason'])for z in out),sum(bool(z['witness'])for z in out),flush=True)
