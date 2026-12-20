"""Independent, shortened saturated-pencil to face-contraction verification."""
import argparse,collections,itertools,json,math,time
from pathlib import Path
from sympy import Matrix,eye,Rational,symbols,Poly
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--seed-file',default='FMM-A979-saturated-pencil-externals-offset0.json');p.add_argument('--face-file',default='FMM-A980-pencil-face-oracle-offset0.json');p.add_argument('--tag',default='full');p.add_argument('--saturation-file',required=True);p.add_argument('--limit',type=int,default=5);a=p.parse_args()
deadline=time.monotonic()+a.seconds
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
I=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
B=json.load(open(a.seed_file))
H=json.load(open(a.saturation_file))
D0={tuple(z['helpers']):z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))}
def intvec(v):
    D=math.lcm(*(int(Rational(x).q)for x in v));return tuple(int(x*D)for x in v)
def rrs(U):
    A=U.T.rref()[0]
    return tuple(tuple(r)for r in A.tolist()if any(r))
def verify(E,H):
    m=E['profile'];D=D0[tuple(E['helpers'])];ax=D['axis'];u,v=[k for k in range(3)if k!=ax]
    J=I+E['helpers'];P=[Matrix([F[k][i]for i in J]) for k in 'uvw'];P=[X[:,list(X.rref()[1])]for X in P]
    L=[tuple(x)for x in D['lines']];S={z:i for i,z in enumerate(L)};n=len(L);d=P[ax].cols
    V=Matrix(L);K=list(V.T.rref()[1]);W=V[K,:].inv()
    def func(i):
        y=[0]*n
        for j,c in zip(D['cuts'][i]['J'],D['cuts'][i]['y']):y[j]=c
        return Matrix(intvec(W*Matrix([y[i]for i in K])))
    def contract(f,rows=None,cols=None,rnk=False):
        X=P[u] if rows is None else P[u][:,rows]
        Y=P[v] if cols is None else P[v][:,cols]
        c=P[ax]*f
        G=X.T*Matrix.diag(*c)*Y
        return G.rank()if rnk else G
    # Verify the saturated row/column obstruction for each claimed pair
    # of exceptional subspaces from original physical contractions.
    cuts=[]
    for z in H['faces']:
        C=z['conflict']
        if not C or C['reason']!='pencil-space':continue
        X,Y=[Matrix(P).T for P in z['external_spaces']]
        group=C['group'];assert group>=n
        N=[[],[]]
        for j in C['tight']:
            rec=H['contraction_records'][j];f=Matrix(rec['f'])
            native=sum(mi for j,mi in enumerate(m)if (V*f)[j])
            act=[any(P.T*f)for P in (X,Y)]
            c=native+sum(act)
            assert c==rec['rank'] and act[group-n]
            M=contract(f)
            assert M.rank()==c
            for k,Z in enumerate((M,M.T)):N[k].extend(Z.T.nullspace())
            if any(Matrix.hstack(*P0).rank()==dim for P0,dim in zip(N,(P[u].cols,P[v].cols))if P0):break
        assert any(Matrix.hstack(*P0).rank()==dim for P0,dim in zip(N,(P[u].cols,P[v].cols))if P0)
        cuts.append((X,Y))
    if not cuts:return dict(verified=False,reason='no validated saturation clause')
    states=[(eye(d),eye(d))];used=[];removed=0;T=symbols('t')
    for pn,A in enumerate(E['pencils']):
        if time.monotonic()>deadline:break
        i,j=A['pair'];f=func(i);g=func(j)
        R0=[g if t is None else Matrix(intvec(f+Rational(t)*g))for t in A['roots']]
        New={}
        for U,V0 in states:
            for a,b in [(R0[0],R0[1]),(R0[1],R0[0])]:
                Y=(a.T*U).nullspace();Z=(b.T*V0).nullspace()
                if not Y or not Z:continue
                Y=U*Matrix.hstack(*Y);Z=V0*Matrix.hstack(*Z)
                # If an exterior factor vanishes identically on this pencil,
                # it cannot have contributed to the verified saturated minor.
                if (not any(f.T*Y)and not any(g.T*Y))or (not any(f.T*Z)and not any(g.T*Z)):continue
                New[(rrs(Y),rrs(Z))]=(Y,Z)
        Old={(rrs(Y),rrs(Z))for Y,Z in states}
        if set(New)==Old:continue
        # Independently validate the only newly used determinant factorization.
        j0,k0=A['minor'];c=A['capacity'];assert len(j0)==len(k0)==c
        Fa,Fb=V*f,V*g;assert sum(r for r,x,y in zip(m,Fa,Fb)if x or y)+2==c
        C0,C1=contract(f,j0,k0),contract(g,j0,k0)
        pred=Poly(A['p'],T);div=Poly(1,T);quot=Poly(A['quotient'],T)
        for r,x,y in zip(m,Fa,Fb):
            if r and (x or y):div*=Poly(x+T*y,T)**r
        assert pred==div*quot and pred.degree()<=c and not pred.is_zero
        prod=Poly(1,T)
        for t in A['roots']:
            if t is not None:prod*=Poly(T-Rational(t),T)
        assert not quot.div(prod)[1]and prod.degree()==quot.degree()
        for h in range(-1,c):assert (C0+h*C1).det(method='bareiss')==pred.eval(h)
        used.append(pn);states=[]
        for Y,Z in New.values():
            if any(A.row_join(Y).rank()==A.cols and B.row_join(Z).rank()==B.cols for A,B in cuts):removed+=1
            else:states.append((Y,Z))
        if not states:break
        if len(states)>1024:break
    return dict(verified=not states,used_pencil_indices=used,validated_cuts=len(cuts),
                eliminated_branches=removed,surviving=sorted([u.cols,v.cols]for u,v in states))
out=[]
lookup={(tuple(v['helpers']),tuple(v['profile'])):v for v in H}
for E in B[:a.limit]:
    H=lookup.get((tuple(E['helpers']),tuple(E['profile'])))
    if H is None:continue
    if not H['closed']:continue
    V=verify(E,H);print(E['helpers'],V,flush=True)
    out.append(dict(helpers=E['helpers'],profile=E['profile'],**V))
with Path(f'FMM-A992-independent-pencil-saturation-verification-{a.tag}.json').open('x')as file:
    json.dump(out,file,indent=2);file.write('\n')
print('TOTAL',len(out),sum(x['verified']for x in out),flush=True)
