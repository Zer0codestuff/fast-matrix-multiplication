"""Independent exact replay for width12: tensor transforms, legality, minors, and case coverage."""
import itertools as it,json,sys
from pathlib import Path
sys.setrecursionlimit(20000)

import sympy as s
from sympy.polys.matrices import DomainMatrix

def read(n):
    return json.loads(Path(n).read_text())
def tensor(W):return {tuple(t):s.Rational(v)for t,v in W}
def check_restrict(T,J):
    P=[{j:k for k,j in enumerate(H)}for H in J]
    return {tuple(Q[i]for Q,i in zip(P,t)):v for t,v in T.items()if all(i in Q for Q,i in zip(P,t))}
def mat(S,d):
    M=s.zeros(*d)
    for i,j,z in S:M[i,j]=s.sympify(z)
    return M
def eq(A,B):
    assert A.shape==B.shape and not any(s.expand(v)for v in A-B)
def ops(M,O):
    I=list(range(M.rows));J=list(range(M.cols));M=M.copy();P=0
    for A in O:
        if A[0]=='pivot':
            _,i,j,c=A;c=s.Rational(c);assert i in I and j in J and c and s.expand(M[i,j]-c)==0
            I.remove(i);J.remove(j)
            for ii in I:
                if M[ii,j]:
                    for jj in J:
                        if M[i,jj]:M[ii,jj]=s.expand(M[ii,jj]-M[ii,j]*M[i,jj]/c)
            P+=1
        elif A[0]=='operation':
            if len(A)==6:
                _,m,i,j,k,c=A;c=s.Rational(c);W=[(j,1),(k,-c)]
            else:
                _,m,i,j,W=A;W=[(k,s.Rational(c))for k,c in W]
            assert any(k==j and c for k,c in W)
            if m==0:
                assert all(k in J for k,c in W)
                for ii in I:M[ii,j]=s.expand(sum(c*M[ii,k]for k,c in W))
            else:
                assert all(k in I for k,c in W)
                for jj in J:M[j,jj]=s.expand(sum(c*M[k,jj]for k,c in W))
        else:raise AssertionError(A)
    return M[I,J],P
def minor(M,I,J,x):
    D=s.QQ.poly_ring(*x)
    W=DomainMatrix.from_Matrix(M.extract(I,J)).convert_to(D)
    return s.Poly(D.to_sympy(W.det()),*x)

def sparse_ambient_and_pin():
    H=next(r for r in read('FMM-A1320-one-plus-core-flattten-bounds.json')if r['index']==51)
    J=[[6,0,28,21,35,20,15,1,14],[0,1,35,28,21,14,15,20],[1,6,21,35,28,15,14,20]]
    X=check_restrict(tensor(H['tensor']),J);assert X==tensor(H['compact_tensor'])
    R=read('FMM-A1336-common-line-substitution-result.json')['51'][0]
    A,b,c=[s.Matrix(list(map(s.Rational,v)))for v in R['factors']]
    N=[s.Matrix(8,8,lambda i,j:X.get((a,i,j),0))for a in range(9)]
    T=sum((2**i*B for i,B in enumerate(N)),s.zeros(8)); assert T.det()
    ell=c.T*T.inv();q=(ell*b)[0];assert q
    assert all((B*T.inv())*b==A[i]*q*b and ell*B*T.inv()==A[i]*q*ell for i,B in enumerate(N))
    Y={t:x for t in it.product(range(9),range(8),range(8))if (x:=X.get(t,0)-A[t[0]]*b[t[1]]*c[t[2]])}
    J=[[i for i in range(9)],[0,1,2,3,4,5,6],[0,1,2,4,5,6,7]]
    assert b==s.eye(8)[:,3] and ell*T==c.T
    X=check_restrict(Y,J);assert X==tensor(R['residual'])
    return X

def stabilizer(T):
    L=read('FMM-A1347-stabilizer-exact-lifts-result.json')['lifts']
    P=[]
    for A in [r for r in L if r['h']==2]:
        V={};Q=s.zeros(7)
        for h,i,j,z in A['lift']:
            u=s.Rational(z)
            if h==2:Q[i,j]=u
            for t,e in T.items():
                if t[h]==j:
                    v=(*t[:h],i,*t[h+1:]);V[v]=V.get(v,0)+u*e
        assert not any(V.values())
        eq(Q,s.Matrix([[s.Rational(v)for v in r]for r in A['target']]))
        P.append(Q)
    assert P[0]==s.eye(7)[:,1]*s.eye(7)[1,:]
    assert P[1]==s.eye(7)[:,3]*s.Matrix([[1,0,-1,-1,-1,1,1]])
    assert not any(P[0]*P[1]) and not any(P[1]*P[0])

def koszul_pencil(T):
    # On axis 2, the quotient by c with ell(c)=1 retains coordinates j ≠ 5.
    X=s.symbols('u0:6');J=[0,1,2,3,4,6];ell=[-1,0,0,0,-1,1,0]
    B=[s.zeros(7,9)for _ in range(6)]
    for (a,b,c),z in T.items():
        for i,k in enumerate(J):B[i][b,a]+=z*(int(k==c)-ell[c]*X[i])
    # Domain is a tuple of 6 vectors in A*. Row (i,j) evaluates B_i x_j−B_j x_i.
    M=s.zeros(105,54)
    for p,(i,j) in enumerate(it.combinations(range(6),2)):
        M[7*p:7*p+7,9*j:9*j+9]=B[i]
        M[7*p:7*p+7,9*i:9*i+9]=-B[j]
    return M,X

def g_basis(e,x):
    G=s.groebner([],*x,domain=s.QQ,order='grevlex')
    for z in e:
        if G.exprs==[1]:break
        y=G.reduce(z)[1]
        if y:G=s.groebner([*G.exprs,y],*x,domain=s.QQ,order='grevlex')
    return G
def same_basis(a,b,x):
    g=g_basis(a,x)
    assert all(not g.reduce(z)[1]for z in b)
    h=g_basis(b,x)
    assert all(not h.reduce(z)[1]for z in a)
def open_cover(M,x,E,C,n):
    tag=C['status']
    if tag=='nonzero equation':
        assert any(z.is_Rational and z for z in E);return []
    if tag=='units':
        _,k=ops(M,C['operations']);assert k>=n;return []
    if tag=='groebner':
        assert g_basis(E,x).exprs==[1];return []
    if tag=='new basis':
        F=list(map(s.sympify,C['basis']));same_basis(E,F,x)
        return open_cover(M,x,F,C['child'],n)
    if tag=='open':
        return [dict((s.Symbol(k),s.sympify(z))for k,z in C['trace'])]
    assert tag=='split'
    P=s.sympify(C['polynomial'])
    def sf(z):return s.Poly(z,*x).sqf_part().monic()
    assert any(z and sf(z)==sf(P)for z in E)
    factors=[p for p,k in s.factor_list(P,*x)[1]]
    assert len(factors)==len(C['children'])
    out=[];F=[]
    for D in C['children']:
        k,e=D['trace'][-1];k=s.Symbol(k);e=s.sympify(e)
        assert k in x and not e.has(k)
        F.append(s.Poly(k-e,*x).monic().as_expr())
        V=M.subs(k,e).applyfunc(s.expand)
        out+=open_cover(V,[v for v in x if v!=k],[s.expand(z.subs(k,e))for z in E],D,n)
    assert sorted(map(str,F))==sorted(str(s.Poly(p,*x).monic().as_expr())for p in factors)
    return out

def main():
    T=sparse_ambient_and_pin(); stabilizer(T);M,u=koszul_pencil(T)
    files=['FMM-A1339-width12-symbolic-hyperplane-projectors-result.json','FMM-A1340-symbolic-affine-unit-elimination-result.json','FMM-A1343-projector-multientry-unit-combinations-result.json']
    total=0
    for i,n in enumerate(files):
        R=next(r for r in read(n)if r['h']==2)
        O=[['pivot',j,k,c]for j,k,c in R['pivots']]if i==0 else R['operations']
        M,k=ops(M,O);total+=k
        assert total==(30,36,39)[i]
        eq(M,mat(R['residual'],R['size']))
    L=read('FMM-A1350-single-exception-line-and-rank-budget-result.json')
    for R in [r for r in read('FMM-A1345-normalized-chart-stabilizer-elimination-result.json')if r['h']==2]:
        a,b=R['ab'];v={u[1]:a,u[3]:1+2*u[0]-u[2]+u[5]-b}
        V=M.subs(v,simultaneous=True).applyfunc(s.expand)
        V,k=ops(V,R['operations']);q=k+total;assert q==R['pivots'];eq(V,mat(R['residual'],R['size']))
        if q>=46:print('chart',a,b,'units',q,flush=True);continue
        X=[z for z in u if z not in v]
        code=f'2{a}{b}'
        P=read(f'FMM-A1346-normalized-chart-selected-minor-ideal-{code}.json')
        E=[]
        for z in P['selected']:
            f=minor(V,z['rows'],z['cols'],X).monic()
            assert f==s.Poly(s.sympify(z['poly']),*X) and f.sqf_part()==s.Poly(s.sympify(z['sqf']),*X)
            E.append(f.sqf_part().as_expr())
        F=list(map(s.sympify,P['ideal']));print('verified original minors',code,len(E),flush=True);same_basis(E,F,X);print('verified ideal',code,flush=True)
        C=read(f'FMM-A1356-normalized-chart-affine-cover-result-{code}.json')
        opens=open_cover(V,X,F,C['certificate'],46-q)
        if b:assert not opens
        else:
            assert opens
            A0=read('FMM-A1357-corrected-affine-line-cover-result.json')
            ALL=set()
            for W,Z in zip(opens,A0['leaves'],strict=True):
                assert W=={s.Symbol(k):s.sympify(e)for k,e in Z['trace']}
                S={k:k for k in X}
                for k,e in W.items():S={j:z.subs(k,e)for j,z in S.items()}
                A=V.subs(S,simultaneous=True)
                if 'point'in Z:
                    assert not A.free_symbols and list(map(str,S.values()))==Z['point']
                    if 'minor' in Z:
                        B=Z['minor'];f=A.extract(B['rows'],B['cols']).det()
                        assert f==s.Rational(B['det'])!=0 and len(B['rows'])==46-q
                    else:ALL.add(tuple(S.values()))
                    continue
                g=s.Symbol(Z['var']);assert A.free_symbols<=set([g])
                assert list(map(str,S.values()))==Z['affine']
                p=s.Poly(0,g)
                for z in Z['minors']:
                    assert len(z['rows'])==len(z['cols'])==46-q
                    f=minor(A,z['rows'],z['cols'],[g]);assert f==s.Poly(s.sympify(z['poly']),g)
                    p=s.gcd(f,p)
                assert p.monic()==s.Poly(s.sympify(Z['gcd']),g).monic()
                roots=p.ground_roots();assert sum(roots.values())==p.degree()
                for r in roots:ALL.add(tuple(z.subs(g,r)for z in S.values()))
            assert ALL=={(-s.Rational(1,2),0,0,0)}
        print('chart',a,b,'minors',len(E),'exception' if opens else 'closed',flush=True)
    c=list(map(s.Rational,L['unique_outside']));ell=[-1,0,0,0,-1,1,0];assert sum(a*b for a,b in zip(c,ell))==1
    assert c[1]==0 and c[0]-c[2]-c[3]-c[4]+c[5]+c[6]==0
    assert c[0]==-s.Rational(1,2) and c[2]==c[4]==c[6]==0
    P=s.Matrix(9,7,lambda a,b:sum(T.get((a,b,c),0)*ell[c]for c in range(7)))
    D=L['contract_minor'];assert P.extract(D['rows'],D['cols']).det()==s.Rational(D['det'])!=0
    U=s.Matrix(9,42,lambda a,i:T.get((a,i//6,[0,1,2,3,4,6][i%6]),0)-P[a,i//6]*c[[0,1,2,3,4,6][i%6]])
    assert U.rank()==8
    Path('FMM-A1358-independent-corrected-width12-rank-result.json').open('x').write(json.dumps(dict(width12_exact_rank=12,field=['Q','C'],residual_assumed=10,exception_contract_rank_ge=4,projected_flatten_rank=8))+'\n')
    print('independently verified all charts and final cut',flush=True)
if __name__=='__main__':main()
