#!/usr/bin/env python3
"""Independent source-to-certificate checks; no use of search generators."""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import product
from math import isqrt,prod
import json
import sympy as sp

H=Path(__file__).resolve().parent
P=H.parent/'packet-compiler'
J=H.parent/'jet-cover'
t=sp.Symbol('t')

def target_of(label):
    if label.startswith('cw'):
        q=int(label[2:])
        return {(0,i,i):1 for i in range(1,q+1)}|{(i,0,i):1 for i in range(1,q+1)}|{(i,i,0):1 for i in range(1,q+1)}
    d={'strassen':(2,2,2),'3':(3,3,3),'4':(4,4,4),'5':(5,5,5),'6':(6,6,6),'233':(2,3,3),'322':(3,2,2)}[label]
    a,b,c=d
    return {(i*b+j,j*c+k,k*a+i):1 for i,j,k in product(range(a),range(b),range(c))}

def replay_terms():
    R=[]
    for p in sorted(H.glob('speedup-*.json')):
        z=json.loads(p.read_text());a,b,c=z['source_shape'];n=z['recovered_slice'];ds=z['actual_dimensions']
        T={tuple(I[i]for i in z['orientation']):v for I,v in target_of(z['source']).items()}|{(a+i,b+i,c):1 for i in range(n)}
        assert T=={(i,j,k):v for i,j,k,v in z['target']} and ds==[a+n,b+n,c+1]
        assert len(z['terms'])==z['source_slots']+z['paid_slice']==z['slots']
        C=Counter()
        for W in z['terms']:
            A=[]
            for a0,d in zip(W,ds):
                Q=[]
                for b0,M in a0.items():
                    i=int(b0);assert 0<=i<d
                    for j,v in M.items():
                        assert type(v) is int and v
                        Q.append((i,int(j),v))
                A.append(Q)
            for (i,p0,u),(j,q,v),(k,s,w) in product(*A):
                m=p0+q+s
                if m<=0:C[m,i,j,k]+=u*v*w
        assert {I:v for I,v in C.items()if v}=={(0,*I):v for I,v in T.items()}
        r=dict(file=p.name,leading_Brent_equations=prod(ds),negative_violations=0,source_slots=z['source_slots'],paid_slice=z['paid_slice'],recovered_slice=n)
        print(r,flush=True);R.append(r)
    return R

def load_source(label):
    if label=='strassen':
        return [[{i:v for i,v in A}for A in S]for S in [
             ([(0,1),(3,1)],[(0,1),(3,1)],[(0,1),(3,1)]),
             ([(2,1),(3,1)],[(0,1)],[(1,1),(3,-1)]),
             ([(0,1)],[(1,1),(3,-1)],[(2,1),(3,1)]),
             ([(3,1)],[(2,1),(0,-1)],[(0,1),(1,1)]),
             ([(0,1),(1,1)],[(3,1)],[(0,-1),(2,1)]),
             ([(2,1),(0,-1)],[(0,1),(1,1)],[(3,1)]),
             ([(1,1),(3,-1)],[(2,1),(3,1)],[(0,1)])]]
    Q={'3':P/'laurent-verified-smirnov333-20-182-approx.json','4':P/'laurent-verified-smirnov444-46-352-approx.json','5':P/'laurent-verified-smirnov555-90-710-approx.json','6':J/'verified-rectangular-composed-6-cube-border140.json','233':H.parent/'secondary-grade'/'adaptive-Laurent-smirnov233-14-108-approx-joint-r14.json','322':P/'laurent-verified-bini223-10-52-approx.json'}
    z=json.loads(Q[label].read_text())
    W=[[{int(i):sum(sp.Rational(v)*t**int(k)for k,v in Q0.items())for i,Q0 in T.items()}for T in U]for U in z['terms']]
    if label=='322':W=[U[2:]+U[:2]for U in W]
    return W

def unit(x):
    n,d=sp.fraction(sp.cancel(x))
    if n==0:return False
    return sp.expand(n).as_leading_term(t).as_coeff_exponent(t)[0] in (sp.expand(d).as_leading_term(t).as_coeff_exponent(t)[0],-sp.expand(d).as_leading_term(t).as_coeff_exponent(t)[0])

def equal(a,b):
    if isinstance(a,sp.MatrixBase):return all(sp.cancel(x-y)==0 for x,y in zip(a,b))
    return sp.cancel(a-b)==0

def expr(s):return sp.sympify(s,locals={'t':t})
def selected(W,n,mode,cols):
    return sp.Matrix([[W[j][mode].get(i,0)for j in cols]for i in range(n)])

def replay_low():
    from sympy.polys.matrices import DomainMatrix
    Q=sp.QQ.frac_field(t)
    def q(v):
        return Q.from_sympy(expr(v) if isinstance(v,str) else sp.sympify(v))
    def dm(M):
        return DomainMatrix([[q(v)for v in row]for row in M],(len(M),len(M[0])),Q)
    def S(M,row,col):return M.extract(list(row),list(col)).to_dense()
    def one(f):
        if not f:return False
        return abs(f.numer[min(f.numer)]/f.denom[min(f.denom)])==1
    def det_fast(A):
        # Polynomial Bareiss with one denominator per row, independently
        # of the ordinary rational Gaussian elimination in the generator.
        M=A.to_list();n=len(M)
        d=None;B=[]
        for row in M:
            v=row[0].denom.ring.one
            for z in row:v=v.lcm(z.denom)
            d=v if d is None else d*v
            B.append([z.numer*v.exquo(z.denom)for z in row])
        s=1;pr=d.ring.one
        for k in range(n-1):
            js=[i for i in range(k,n)if B[i][k]]
            if not js:return Q.zero
            j=min(js,key=lambda i:len(B[i][k]))
            if j!=k:B[j],B[k]=B[k],B[j];s=-s
            x=B[k][k]
            for i in range(k+1,n):
                for j in range(k+1,n):
                    B[i][j]=(B[i][j]*x-B[i][k]*B[k][j]).exquo(pr)
            pr=x
        return Q.from_sympy((s*B[-1][-1]).as_expr()/d.as_expr())
    def inverse_lu(A):
        B=A.to_list();n=len(B);p=list(range(n))
        for k in range(n):
            ids=[j for j in range(k,n)if B[j][k]]
            assert ids
            j=min(ids,key=lambda i:(len(B[i][k].numer)+len(B[i][k].denom),sum(bool(v)for v in B[i][k+1:])))
            if k!=j:B[j],B[k]=B[k],B[j];p[j],p[k]=p[k],p[j]
            for i in range(k+1,n):
                if not B[i][k]:continue
                B[i][k]/=B[k][k];v=B[i][k]
                for h in range(k+1,n):
                    if B[k][h]:B[i][h]-=v*B[k][h]
        R=[[Q.zero]*n for _ in range(n)]
        for j in range(n):
            v=[Q.zero]*n
            for i in range(n):v[i]=Q(int(p[i]==j))-sum((B[i][k]*v[k]for k in range(i)if B[i][k]and v[k]),Q.zero)
            for i in range(n-1,-1,-1):
                R[i][j]=(v[i]-sum((B[i][k]*R[k][j]for k in range(i+1,n)if B[i][k]and R[k][j]),Q.zero))/B[i][i]
        Z=DomainMatrix(R,(n,n),Q)
        assert (A*Z).to_list()==[[Q(int(i==j))for j in range(n)]for i in range(n)]
        return Z
    def equal_m(A,B):return A.to_list()==B.to_list()
    R=[]
    files=[*H.glob('simultaneous-*.json'),*H.glob('hierarchical-*.json')]
    import sys
    for p in sorted(z for z in files if not z.name.endswith('audit.json') and (len(sys.argv)==1 or z.stem in sys.argv[1:])):
        z=json.loads(p.read_text());base=z['label'];W=load_source(base)
        a,b,c=z['orientation'];n=z['flattening_shape'];r=len(W)
        I=z['common_basis'];J=z['updated_gates'];k=len(J);E=[i for i in range(r)if i not in I+J]
        assert r==z['source_rank'] and n-k==z['paid_rank'] and r-n-k==z['recovered_rank']
        def leg(mode,ids):return dm([[W[j][mode].get(i,0)for j in ids]for i in range(n)])
        A=leg(a,I);B=leg(b,I)
        for M,key in [(A,'detA'),(B,'detB')]:
            det=det_fast(M)
            assert det==q(z[key]) and one(det)
        print('native unit determinants verified',p.name,flush=True)
        A1=inverse_lu(A);B1=inverse_lu(B)
        U=A1*leg(a,J);V=B1*leg(b,J)
        U0=U.to_list();V0=V.to_list()
        C=DomainMatrix([[V0[i][g]*U0[i][h]for i in range(n)]for g,h in product(range(k),repeat=2)if g!=h],(k*(k-1),n),Q)
        Z=z.get('upper',z)
        l=[q(x)for x in Z['base_dual']];D=DomainMatrix([[l[i] if i==j else Q.zero for j in range(n)]for i in range(n)],(n,n),Q)
        G=(V.transpose()*D*U).to_list();mu=[G[i][i]for i in range(k)]
        assert all(not G[i][j]for i,j in product(range(k),repeat=2)if i!=j) and all(one(x)for x in l+mu)
        assert mu==[q(w)for w in Z['correction_inner']]
        f=Z['pivots']
        top=z.get('upper_rows',list(range(k*(k-1))))
        N=S(C,top,f)
        print('orthogonality and leading weights verified',p.name,flush=True)
        det=det_fast(N)
        assert one(det) and det==q(Z['unit_det'])
        AE=A1*leg(a,E);BE=B1*leg(b,E)
        W0=(V.transpose()*D*AE).to_list();W1=(BE.transpose()*D*U).to_list()
        D1=DomainMatrix([[-W0[i][j]*W1[j][h]for j in range(len(E))]for i,h in product(range(k),repeat=2)if i!=h],(k*(k-1),len(E)),Q)
        if 'lower' in z:
            tail=z['lower_rows'];L=z['lower']
            Q0=dm(z['dependence'])
            assert equal_m(S(C,tail,range(n)),Q0*S(C,top,range(n)))
            M=S(D1,tail,range(len(E)))-Q0*S(D1,top,range(len(E)))
            e=dm([[x]for x in L['base_dual']])
            assert all(one(x[0])for x in e.to_list()) and not any(x[0]for x in (M*e).to_list())
            de=det_fast(S(M,range(M.shape[0]),L['pivots']))
            assert one(de) and de==q(L['unit_det'])
        else:e=dm([[1]for _ in E])
        # Exact compatibility on the lower rows is checked above. For the
        # single layer the unit pivot by itself certifies the exact solution
        # of the first perturbation for every right-hand side. Recheck one
        # explicit rational specialization without expanding huge series.
        rs=S(D1,top,range(len(E)))*e
        checked=False
        for z0 in (2,3,5,7,11,13,17):
            try:
                def ev(v):
                    Q1=sp.cancel(v.as_expr().subs(t,z0))
                    if not Q1.is_Rational:raise ValueError
                    return Q1
                A0=sp.Matrix([[ev(x)for x in row]for row in N.to_list()])
                if not A0.det():continue
                q0=sp.Matrix([ev(row[0])for row in rs.to_list()])
                delta=-A0.inv()*q0
                C0=sp.Matrix([[ev(x)for x in row]for row in S(C,range(C.shape[0]),f).to_list()])
                R0=sp.Matrix([ev(row[0])for row in (D1*e).to_list()])
                assert C0*delta+R0==sp.zeros(C.shape[0],1)
                checked=True;break
            except ValueError:pass
        assert checked
        stat=dict(file=p.name,slot_count=r,paid_width=n-k,unit_native_basis=True,unit_implicit_pivot=True,unit_decrement_weights=k,other_active_gates=len(E),first_perturbation_verified=True)
        print(stat,flush=True);R.append(stat)
        outname='independent-unit-progress.json' if len(sys.argv)==1 else 'independent-selected-'+'-'.join(sys.argv[1:])+'.json'
        (H/outname).write_text(json.dumps(R,separators=(',',':'))+'\\n')
    return R

def cw_checks():
    r=[]
    for q,h in [(2,2),(2,3),(3,2),(5,2)]:
        m=q+1
        D={w:k+1 for k,w in enumerate(product(range(m+1),repeat=h))}
        def left(i,w):return int(i==w)-int(w==m-1)+0 if w<m else 0
        C=Counter()
        right=list(product(range(q),repeat=h))
        for x,y in product(right,repeat=2):
            for w,d in D.items():
                a=prod(left(i,k)for i,k in zip(x,w))
                b=prod(int(i==k or k==m)for i,k in zip(y,w))
                C[x,y]+=a*b*d
        assert {I:v for I,v in C.items()if v}=={(I,I):D[I]for I in right}
        row=dict(CW_q=q,power=h,independent_entries=len(right)**2,minimal_paid_rank=q**h)
        print(row,flush=True);r.append(row)
    return r

def main():
    report=dict(materialized=replay_terms(),units=replay_low(),canonical_cw_controls=cw_checks())
    import sys
    outname='independent-audit.json' if len(sys.argv)==1 else 'independent-audit-'+'-'.join(sys.argv[1:])+'.json'
    (H/outname).write_text(json.dumps(report,separators=(',',':'))+'\n')
if __name__=='__main__':main()
