"""Exact curve specializations using one-factor collisions and matrix-group rank collapses."""
import argparse,collections,itertools,json,math
from pathlib import Path
from fractions import Fraction as Q
import sympy as sp
p=argparse.ArgumentParser();p.add_argument('--input',default='FMM-A954-helper-tangent-newton-lift.json');p.add_argument('--tag',default='0');a=p.parse_args()
s=Path('fmm_a956_rational_curve_specializations.py').read_text()
exec(s[s.index("s=Path('fmm_a878"):s.index('out=[];w=None;captured=[]')])
def groups(T,k):
    G=collections.defaultdict(list)
    for i,t in enumerate(T):G[t[k]].append(i)
    return G
def joint_compress(T,axis):
    best=tuple(T);G=groups(T,axis);u,v=[k for k in range(3)if k!=axis]
    out=[];gain=0
    for z,J in G.items():
        if len(J)==1:out.append(T[J[0]]);continue
        M=sum((sp.Rational(T[i][3])*sp.Matrix(T[i][u])*sp.Matrix([T[i][v]])for i in J),
              sp.zeros(len(T[J[0]][u]),len(T[J[0]][v])))
        C=M.columnspace()
        if len(C)>=len(J):out.extend(T[i]for i in J);continue
        gain+=len(J)-len(C)
        if C:
            X=sp.Matrix.hstack(*C);Y=X.gauss_jordan_solve(M)[0]
            assert X*Y==M
            for j in range(len(C)):
                W=[None]*3;W[axis]=z;W[u]=list(map(Q,X[:,j]));W[v]=list(map(Q,Y[j,:]))
                out.append(term(W))
    return merge(out) if gain else best
def compress(T):
    T=merge(T)
    while True:
        S=min([joint_compress(T,ax)for ax in range(3)],key=len)
        if len(S)>=len(T):return T
        T=S
def polynomial_points(Y,D):
    po=P(D);degree=len(Y)-1
    V=[[[P([Y[k][i][j][c]for k in range(degree+1)])for c in range(len(v))]for j,v in enumerate(t)]for i,t in enumerate(Y[0])]
    rats=set(Q(x)for x in po.ground_roots())
    alg=set();group_counts=[]
    def collect(A):
        if A is None:return
        for f,e in A.factor_list()[1]:
            if f.degree()==1:rats.add(Q(-f.nth(0)/f.nth(1)))
            elif f.degree()>=2:alg.add(str(f.monic().as_expr()))
    def gcd_set(L):
        g=None
        for f in L:
            if f.is_zero:continue
            g=f if g is None else sp.gcd(g,f)
            if g.degree()==0:return g
        return g
    for A in V:
        for B in A:collect(gcd_set(B))
    for k in range(3):
        P0=list(range(len(V)))
        def root(i):
            while P0[i]!=i:P0[i]=P0[P0[i]];i=P0[i]
            return i
        for i,j in itertools.combinations(range(len(V)),2):
            A,B=V[i][k],V[j][k]
            g=gcd_set(A[r]*B[s]-A[s]*B[r]for r,s in itertools.combinations(range(len(A)),2))
            if g is None:P0[root(i)]=root(j)
            else:collect(g)
        G=collections.defaultdict(list)
        for i in range(len(V)):G[root(i)].append(i)
        u,v=[i for i in range(3)if i!=k]
        group_counts.append(sorted(len(J)for J in G.values()if len(J)>1))
        for J in G.values():
            if len(J)<2:continue
            z=next(i for i,f in enumerate(V[J[0]][k])if not f.is_zero)
            W=sum((V[i][k][z].as_expr()*sp.Matrix([q.as_expr()for q in V[i][u]])
                 *sp.Matrix([[q.as_expr()for q in V[i][v]]])for i in J),
                   sp.zeros(len(V[J[0]][u]),len(V[J[0]][v])))
            P1,rows=W.T.rref();C,cols=W[list(rows),:].rref()
            r=len(cols)
            if r<len(J):raise RuntimeError('generic matrix-group rank drop contradicts verified seed')
            # Any rank drop occurs at a root of this nonzero rank-size minor.
            d=sp.Poly(W.extract(list(rows),list(cols)).det(),Z)
            assert not d.is_zero;collect(d)
    return rats,alg,group_counts
out=[];w=None
for ix,R in enumerate(json.load(open(a.input))):
    if 'verified_curve'not in R:continue
    V=R['verified_curve'];D=list(map(Q,V['denominator']))
    Y=[[[list(map(Q,v))for v in t]for t in M]for M in V['factor_numerator']]
    T0=expand_normal([term(t)for t in Y[0]])
    points,algebraic,groups0=polynomial_points(Y,D);S=[]
    for x in sorted(points)+[None]:
        f,stat,sing=constant(Y,D,x or Q(0),inf=x is None)
        Z0=compress(f)
        assert expand_normal(Z0)==T0
        S.append(dict(parameter=str(x)if x is not None else 'infinity',rank1_before=len(f),rank1_after=len(Z0),valuation=stat))
        if len(Z0)<=18:
            w=lift(Z0,I+R['helpers'],f'{a.tag}-group-{ix}');print('VERIFIED',w,flush=True);break
    print(R['helpers'],'points',S,'fixed groups',groups0,'algebraic candidates',sorted(algebraic),flush=True)
    out.append(dict(helpers=R['helpers'],points=S,algebraic=sorted(algebraic),groups=groups0))
    if w:break
with Path(f'FMM-A957-group-rank-curve-specializations-{a.tag}.json').open('x')as f:
    json.dump(dict(results=out,witness=w),f,separators=(',',':'),default=str);f.write('\n')
print('TOTAL',len(out),'witness',w,flush=True)
