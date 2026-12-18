"""Recompute C26 pencil identities with raw coordinate charts and eigenprojectors."""
from pathlib import Path
from itertools import product
import json,sys
import sympy as sp
from audit_C26_parametric_scope import factor_check
D=Path(__file__).resolve().parent
C=D.parent/'astra-C'
sys.path.insert(0,str(C))
import C22_symbolic_six as X

def column_chart(columns,target):
    # Independent coordinate restrictions, not a basis expansion chosen by C.
    echelon=[];selected=[]
    for key,v in columns:
        w=list(v)
        for k,r in echelon:
            t=w[k]
            if t:w=[q-t*p for q,p in zip(w,r)]
        if not any(w):continue
        k=next(i for i,t in enumerate(w) if t);z=w[k]
        echelon.append((k,[t/z for t in w]))
        selected.append((key,v,z))
    assert len(selected)==target,(len(selected),target)
    return selected

def certificate():
    d=14;p0,p2=X.basis_pivots(d,3);T=X.E_labels(d)
    J={a:X.Joint([X.E_symbolic(T[i],d) for i in p],a) for a,p in ((0,p0),(2,p2))}
    m,s=sp.symbols('m λ')
    out=[]
    for site in (0,2,3):
        F=[('boundary',(site,),slot) for slot in (14,16,15,23,0)]
        role=[]
        for a,k in ((2,2),(0,4),(1,4)):
            if a==1:
                rr=list(product(range(2),range(8)))
                CC=product(rr,rr)
                def fun(t,u,v):return X.co(0,1,t,u,v)
            else:
                CC=X.coords(F[0],a)
                def fun(t,u,v):return J[a].linear(t,u,v)
            role.append(column_chart((((u,v),tuple(fun(t,u,v) for t in F)) for u,v in CC),k))
        bases=[sp.Matrix(4,4,lambda i,j:sum(a*b*c for a,b,c in zip(p[1],role[1][i][1],role[2][j][1])).as_expr()) for p in role[0]]
        A,B=bases
        det=sp.factor((A+s*B).det(method='domain-ge'))
        for lam in range(5):
            H=A+lam*B;dg=sp.factor(H.det(method='domain-ge'))
            if not dg:continue
            try: dp=factor_check(dg)
            except AssertionError:continue
            break
        else: raise RuntimeError('No pole-free pivot')
        # Construct three spectral projectors directly, and verify trace and
        # exact reconstruction. Each is rational and remains defined for m>=5.
        q=sp.Poly(det.subs(s,s+lam),s,domain=sp.QQ.frac_field(m)).ground_roots()
        rr={sp.cancel(-1/b):g for b,g in q.items()};rr[sp.Integer(0)]=4-sum(rr.values())
        assert len(rr)==3 and sorted(rr.values())==[1,1,2],(site,rr)
        I=sp.eye(4);N=(H.inv()*B).applyfunc(sp.cancel)
        Ps=[]
        for r,v in rr.items():
            Ps.append(sp.eye(4))
            for z in rr:
                if r==z:continue
                factor_check(r-z)
                Ps[-1]=(Ps[-1]*(N-z*I)/(r-z)).applyfunc(sp.cancel)
            P=Ps[-1]
            assert ((P*P-P).applyfunc(sp.cancel)).is_zero_matrix
            assert ((N*P-r*P).applyfunc(sp.cancel)).is_zero_matrix
            assert sp.cancel(sp.trace(P))==v
        assert (sum(Ps,sp.zeros(4))-I).applyfunc(sp.cancel).is_zero_matrix
        cp=[factor_check(v.as_expr()) for G in role for _,_,v in G]
        r=dict(site=site,chart_coordinates=[[x[0] for x in G] for G in role],chart_pivots=cp,
               det=str(det),regular_parameter=lam,regular_det=dp,
               independently_verified_spectral_projector_traces={str(k):v for k,v in rr.items()})
        print(r,flush=True)
        out.append(r)
        (D/'audit_C26_independent_pencils_result.json').write_text(json.dumps(out,indent=2,default=lambda x:int(x))+'\n')

if __name__=='__main__':certificate()
