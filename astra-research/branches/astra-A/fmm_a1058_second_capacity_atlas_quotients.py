"""Use the whole native-annihilator quotient to reconstruct outside directions."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint,sympy as sp,z3
p=argparse.ArgumentParser();p.add_argument('--offset',type=int,default=0);p.add_argument('--limit',type=int,default=1)
p.add_argument('--seconds',type=int,default=65);p.add_argument('--profiles',type=int,default=100);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
s=Path('fmm_a974_two_external_cocircuit_occupancy.py').read_text();exec(s[s.index('def rk('):s.index('def run(')])
D0={tuple(z['helpers']):z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))}
D1=D0[(17,236,243,248,249)]
M=[list(map(int,l.split()[1:]))for l in Path('FMM-A1054-second-three-external-capacity-atlas-round2.log').read_text().splitlines() if l.startswith('CAPACITY ')]
assert 'complete' in Path('FMM-A1054-second-three-external-capacity-atlas-round2.log').read_text().splitlines()[-1]
H=[dict(helpers=D1['helpers'],unknown=M)]
C0={tuple(z['helpers']):z for z in json.load(open('FMM-A1002-projection-koszul-cuts-e3-offset0.json'))}
def st(V,r):
    return sp.Matrix.hstack(*V)if V else sp.zeros(r,0)
def record(M):
    return [[str(x)for x in r]for r in M.tolist()]
def run(E,H):
    ax=E['axis'];u,v=[k for k in range(3)if k!=ax];T=compact(I+E['helpers'])
    L=[tuple(x)for x in E['lines']];S={z:i for i,z in enumerate(L)};n=len(L)
    W=sp.Matrix(L);assert W.rank()==W.cols
    Z=[sp.zeros(len(T[0][u]),len(T[0][v]))for j in L]
    for t in T:
        v0=list(t[ax]);f=math.gcd(*v0)*(1 if next(x for x in v0 if x)>0 else -1)
        Z[S[tuple(x//f for x in v0)]]+=f*sp.Matrix(t[u])*sp.Matrix(t[v]).T
    D=E['cuts']

    X0=[sum((c*M for c,M in zip(z['y'],[Z[j]for j in z['J']])),sp.zeros(*Z[0].shape))for z in D]
    C=C0[tuple(E['helpers'])]['cuts']
    flat=[]
    for z in C:
        J=z['J'];r=z['rank'];sides=[]
        for k in range(2):
            B=sp.Matrix.hstack(*[(X0[i]if k==0 else X0[i].T)for i in J])
            R=flint.nmod_mat((np.array(B.tolist(),dtype=np.int64)%101).tolist(),101).rank()
            if R==r:sides.append(k)
        if sides:flat.append((J,r,sides,z['sup']))
    out=[]
    for m in H['unknown'][:a.profiles]:
        if time.monotonic()>deadline:break
        e=18-sum(m);J=[i for i in range(n)if m[i]];V=W[J,:]
        Q=V.nullspace();dim=len(Q)
        if not dim:continue
        X=[sum((c*M for c,M in zip(W*q,Z)if c),sp.zeros(*Z[0].shape))for q in Q]
        P=sp.Matrix.hstack(*X);R=sp.Matrix.hstack(*(w.T for w in X));e1=rk(P);e2=rk(R)
        rec=dict(helpers=E['helpers'],profile=m,quotient_dim=dim,quotient_functionals=[record(q)for q in Q],modals=[e1,e2])
        both={}
        for J0,r,sides,sup in flat:
            if r==sum(m[j]for j in sup)+e:
                for k in sides:both.setdefault(k,J0)
        rec['independent_outside_axes']={str(k):w for k,w in both.items()}
        rec['forced_visible_count']=(e1 if e1==e2 and len(both)==2 else None)
        if max(e1,e2)>e or e1!=e2 and len(both)==2:r=dict(reason='quotient-flattening')
        elif min(e1,e2)!=max(e1,e2):r=dict(reason='loose-shape')
        else:
            U=st(P.columnspace(),P.rows);V=st(R.columnspace(),R.rows)
            rec['physical_uw_spaces']=[record(U),record(V)]
            r=dict(reason='square-exterior-rank-tight');ee=e;e=e1
            if dim>=2:
                A=[U.gauss_jordan_solve(x)[0].T for x in X]
                A=[V.gauss_jordan_solve(x)[0].T for x in A]
                assert all(U*x*V.T==y for x,y in zip(A,X))
                B=None
                for coeff in itertools.product((0,1,-1,2),repeat=len(A)):
                    M=sum((c*x for c,x in zip(coeff,A)),sp.zeros(e))
                    if M.det():B=M;break
                if B is None:r=dict(reason='singular-square-pencil',compact=[record(x)for x in A])
                else:
                    Mi=B.inv();C=[x*Mi for x in A]
                    bad=[(i,j)for i,j in itertools.combinations(range(len(C)),2)if C[i]*C[j]!=C[j]*C[i]]
                    if bad:r=dict(reason='noncommuting-square-pencil',pair=bad[0],compact=[record(x)for x in A])
                    else:
                        groups=[(sp.eye(e),[])]
                        failed=None
                        for z in C:
                            T0=[]
                            for G,q in groups:
                                K=G.gauss_jordan_solve(z*G)[0];EV=K.eigenvects()
                                if any(len(L0)!=m_ for _,m_,L0 in EV):failed='nonsemisimple-square-pencil';break
                                if any(not x.is_Rational for x,_,_ in EV):failed='nonsplit-Q-square-pencil';break
                                for x,k,L0 in EV:T0.append((G*sp.Matrix.hstack(*L0),[*q,x]))
                            if failed:break
                            groups=T0
                        if failed:r=dict(reason=failed,compact=[record(x)for x in A],normalizer=coeff)
                        else:
                            V0=sp.Matrix.hstack(*[G for G,q in groups]);Rh=V0.inv()*B;poses=[];h=0
                            for G,q0 in groups:
                                k=G.cols;poses.append(dict(multiplicity=k,quotient_weights=list(map(str,q0)),
                                    U=record(U*G),W=record(V*Rh[h:h+k,:].T)))
                                h+=k
                            assert h==e
                            # Cross-check the reconstructed exterior quotient tensor before recording.
                            for j,M in enumerate(X):
                                M0=sum((sp.Rational(z['quotient_weights'][j])*sp.Matrix(z['U'])*sp.Matrix(z['W']).T for z in poses),sp.zeros(*X[0].shape))
                                assert M0==M
                            r=dict(reason='matched-square-pencils',groups=poses,normalizer=coeff,
                                   compact=[record(x)for x in A])
        rec.update(r);print(E['helpers'],m,dim,[e1,e2],r['reason'],sorted(both),[g['multiplicity']for g in r.get('groups',[])],flush=True);out.append(rec)
    return out
out=[]
for E in H:
    if E['helpers']in R:out.extend(run(D0[tuple(E['helpers'])],E))
with Path(f'FMM-A1039-capacity-atlas-quotients-offset{a.offset}.json').open('x')as file:
    json.dump(out,file,indent=2);file.write('\n')
print('TOTAL',len(out),collections.Counter(x['reason']for x in out),flush=True)
