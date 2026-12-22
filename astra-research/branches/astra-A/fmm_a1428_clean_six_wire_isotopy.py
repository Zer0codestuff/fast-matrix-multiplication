"""Seek exact equivalence of the two six-pin completion problems via their wire bases."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fractions import Fraction as Q
from fmm_a1380_odd_saturation_cyclic_profile_csp import tables
from fmm_a1386_central_cycle_box_cover_all_marginals_full import setup
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project
from fmm_a1334_independent_spectral_pin_replay import readtensor
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue

def ray(W):
    a=next(x for x in W if x);return tuple(v/a for v in W)
def basis_from_ann(U):
    assert all(A.rank()==1 for A in U)
    return [A.columnspace()[0]for A in U],[A.rowspace()[0].T for A in U]
def aligned(Z):
    C=[[sp.Matrix(list(map(sp.Rational,v)))for v in W]for W in Z['centers']]
    loc={}
    for A in Z['pair']:
        a,b=A['axes'];M=[sp.Matrix([[sp.Rational(v)for v in r]for r in W])for W in A['annihilator']]
        V,W=basis_from_ann(M);loc[a,b]=[(ray(v),ray(w))for v,w in zip(V,W)]
    V0=[a for a,b in loc[0,1]]
    V1=[b for a,b in loc[0,1]]
    D=dict(loc[0,2]);V2=[D[a]for a in V0]
    return [[sum((c*x for c,x in zip(u,W)),sp.zeros(9,1))for u in V]for W,V in zip(C,[V0,V1,V2])]
def zerochar(A):
    pass
def center(T,L):
    Y=T
    for h in range(3):Y=project(Y,h,L[h])
    return Y
def signs(A,B):
    P={}
    for (i,j,k),a in A.items():
        b=B[i,j,k];assert abs(a)==abs(b)
        x=(1<<i)|(1<<(j+3))|(1<<(k+6))|((a!=b)<<9)
        while x:
            t=(x&-x).bit_length()-1
            if t not in P:P[t]=x;break
            x^=P[t]
    if 9 in P:return None
    x=1<<9
    for k in sorted(P,reverse=True):
        if (P[k]&x).bit_count()%2:x|=1<<k
    return [[-1 if x>>(3*h+i)&1 else 1 for i in range(3)]for h in range(3)]
def wires(T,P,h):
    Y=T
    for g in range(3):
        if g!=h:Y=project(Y,g,P[g])
    D=co.defaultdict(lambda:sp.zeros(9,1))
    for t,z in Y.items():D[(*t[:h],*t[h+1:])][t[h]]=z
    return dict(D)
def clean_rep(T,E,G):
    D=T.copy()
    for i,W in enumerate(E):
        h=next(a for a in range(3)if a not in W)
        J=[j for j,A in enumerate(E)if h not in A]
        M=sp.Matrix([list(G[j])for j in J]);Q,p=M.gauss_jordan_solve(sp.eye(len(J))[:,J.index(i)])
        u=Q.subs(dict.fromkeys(p,0));V={**W,h:u}
        for t in it.product(*(range(9)for _ in range(3))):
            a=sp.prod(V[g][t[g]]for g in range(3))
            if a:
                z=D.get(t,0)-a
                if z:D[t]=z
                else:D.pop(t,None)
    assert all(not project(D,h,[G[i]for i,A in enumerate(E)if h not in A])for h in range(3))
    return D
def matrix_coords(U):
    I=list(U.T.rref()[1]);return sp.Matrix(U[I,:]).inv()*sp.eye(9)[I,:]
def transform(T,V):
    R=T
    for h in range(3):R=project(R,h,[V[h][j,:].T for j in range(V[h].rows)])
    return R
def swap_edges(E,R):
    I=[];J=[]
    for a,b in it.combinations(range(3),2):
        I.append([i for i,G in enumerate(E)if a in G and b in G])
        J.append([j for j,G in enumerate(R)if a in G and b in G])
    for signs in it.product(range(2),repeat=3):
        D={}
        for i,j,z in zip(I,J,signs):D.update(zip(i,reversed(j)if z else j))
        yield D
def main():
 H=json.loads(Path('FMM-A1426-dense-rankone-scalar-block-peeling-result.json').read_text())[0]
 K=json.loads(Path('FMM-A1376-two-plus-core-scalar-structures-result.json').read_text())[0]
 A=readtensor(H['tensor']);B=readtensor(K['residual']);S=tables()
 J=json.loads(Path('FMM-A1412-missing-pin-forced-by-clean-slice-result.json').read_text())
 E=[];C=[]
 for W in J:
    a,b,c=W['axes'];u,v=(sp.Matrix(list(map(sp.Rational,r)))for r in W['pairs'])
    E.append({a:u,b:v});C.append(sp.Matrix(list(map(sp.Rational,W['functional']))))
 Wright=clean_rep(B,E,C);P,_=setup();Y=center(B,P)
 L=json.loads(Path('FMM-A1427-seventeen-core-six-pin-wire-geometry-result.json').read_text())
 M0=aligned(L)
 F0=[{int(h):sp.Matrix(list(map(sp.Rational,v)))for h,v in W.items()}for W in L['edges']]
 G0=[];Q0=[list(map(lambda v:sp.Matrix(list(map(sp.Rational,v))),W))for W in L['clean']]
 for W in F0:
    h=next(i for i in range(3)if i not in W);g,b=(h+1)%3,(h+2)%3
    Z=sp.Matrix(9,9,lambda i,j:sum(u*A.get(tuple({g:i,b:j,h:k}[u0]for u0 in range(3)),0)for k,u in enumerate(Q0[h][0])))
    N=[]
    for q in Q0[h]:
        W0=sp.Matrix(9,9,lambda i,j:sum(z*A.get(tuple({g:i,b:j,h:k}[t]for t in range(3)),0)for k,z in enumerate(q)))
        N.append(sp.Matrix(list(W0)))
    z,p=sp.Matrix.hstack(*N).gauss_jordan_solve(sp.Matrix(list(W[g]*W[b].T)));assert not p
    G0.append(sum((a*v for a,v in zip(z,Q0[h])),sp.zeros(9,1)))
 V0=clean_rep(A,F0,G0)
 Wires={h:wires(B,P,h)for h in range(3)}
 ncent=0;nmap=0;best=None
 for pi in it.permutations(range(3)):
    A0={tuple(t[i]for i in pi):z for t,z in A.items()}
    T0={tuple(t[i]for i in pi):z for t,z in V0.items()}
    M1=[M0[i]for i in pi];F=[{pi.index(h):v for h,v in Z.items()}for Z in F0]
    X0=center(A0,M1)
    for K0 in it.product(it.permutations(range(3)),repeat=3):
        B0={tuple(K0[h].index(t[h])for h in range(3)):z for t,z in X0.items()}
        if set(B0)!=set(Y)or any(abs(v)!=abs(Y[t])for t,v in B0.items()):continue
        sigma=signs(B0,Y)
        if sigma is None:continue
        L1=[[sigma[h][i]*M1[h][K0[h][i]]for i in range(3)]for h in range(3)]
        assert center(A0,L1)==Y
        ncent+=1
        X={h:wires(A0,L1,h)for h in range(3)};D1=[];D2=[]
        for h in range(3):
            assert set(X[h])==set(Wires[h]);I=sorted(X[h])
            D0=sp.Matrix.hstack(*(X[h][i]for i in I));E0=sp.Matrix.hstack(*(Wires[h][i]for i in I))
            f=next(W[h]for W in F if h in W and D0.row_join(W[h]).rank()==7)
            e=next(W[h]for W in E if h in W and E0.row_join(W[h]).rank()==7)
            D1.append(matrix_coords(D0.row_join(f)));D2.append(matrix_coords(E0.row_join(e)))
        T1=transform(T0,D1);R1=transform(Wright,D2)
        for k in swap_edges(F,E):
            U=[];started=True
            for h in range(3):
                x=sp.Matrix(sp.symbols('z:'+str(7)));p=sp.symbols('l:4')
                D3=sp.eye(7);D3[:,6]=x;L=[]
                j=0
                for i,V in enumerate(F):
                    if h not in V:continue
                    L+=list(D3*D1[h]*V[h]-p[j]*D2[h]*E[k[i]][h]);j+=1
                sol=list(sp.linsolve(L,[*x,*p]))
                if not sol:started=False;break
                u=sol[0]
                if any(z.free_symbols for z in u):
                    # Only explicit rational choices are a positive proof; do not infer impossibility.
                    F0=set().union(*(z.free_symbols for z in u));v=next((tuple(z.subs(dict(zip(sorted(F0,key=str),t)))for z in u)for t in it.product((1,-1,2),repeat=len(F0)) if all(z.subs(dict(zip(sorted(F0,key=str),t))) for z in u[6:])),None)
                    if v is None:started=False;break
                    u=v
                if not all(u[6:]):started=False;break
                D3[:,6]=sp.Matrix(u[:7]);U.append(D3)
            if not started:continue
            nmap+=1
            X1=transform(T1,U);Z={}
            for t in set(X1)|set(R1):
                q=X1.get(t,0)-R1.get(t,0)
                if q:Z[t[0]*49+t[1]*7+t[2]]=Q(q)
            C=[]
            for W0 in E:
                q=next(h for h in range(3)if h not in W0)
                b0={h:{i:Q(v)for i,v in enumerate(D2[h]*z)if v}for h,z in W0.items()}
                for i in range(7):
                    B0={**b0,q:{i:Q(1)}}
                    C.append({t[0]*49+t[1]*7+t[2]:B0[0][t[0]]*B0[1][t[1]]*B0[2][t[2]]for t in it.product(*(B0[h].keys()for h in range(3)))})
            a=residue(Z,pivots(C))
            count=len(a)
            if best is None or count<best:
                best=count;print('best matching discrepancy beyond free pins',best,'axis',pi,'centers',ncent,'lifts',nmap,flush=True)
            if not a:
                with Path('FMM-A1428-clean-six-wire-isotopy-exact-result.json').open('x')as file:
                    json.dump(dict(exact=True,perm=pi,pin_mapping=k,left_coords=[W.tolist()for W in D1],right_coords=[W.tolist()for W in D2],maps=[W.tolist()for W in U],pair_space_dimension=len(pivots(C))),file,default=str,indent=2)
                print('EXACT AFFINE EQUIVALENCE',flush=True);return
 print(ncent,nmap,best,flush=True)
 with Path('FMM-A1428-clean-six-wire-isotopy-result.json').open('x')as file:json.dump(dict(exact=False,center=ncent,lifts=nmap,best=best),file)
if __name__=='__main__':main()
