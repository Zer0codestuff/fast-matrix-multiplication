"""Find general marked matrix spaces by exact linear constraints after split retraction."""
import argparse,collections,glob,itertools,json,random,time
from pathlib import Path
import sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--q',type=int,default=3)
p.add_argument('--offset',type=int,default=0);p.add_argument('--trials',type=int,default=10);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(7097831)
S=Path('fmm_a931_rational_widthfive_multi_mark.py').read_text()
S=S[S.index("S=Path('fmm_a854"):S.index('def search_g')]
exec(S,globals()) # core certificates and compact function.
def Lin(A,B):
    if A.row_join(B).rank()!=A.rank():return None
    X=A.gauss_jordan_solve(B)[0];return X.subs({v:0 for v in X.free_symbols})
def lift_outer(D,free):
    """Bound all affected outer slices by their possible factor spans."""
    if free==0:
        X=sp.Matrix.hstack(*[(A[i]*B[i].T).reshape(72,1)for i in range(7)])
        Y=sp.Matrix.hstack(*[Q.reshape(72,1)for Q in D])
        return X.row_join(Y).rank()==7+Y.rank()
    C=A if free==2 else B
    R=[H*Q for Q in D]
    Y=sp.Matrix.hstack(*[Q.T for Q in R]);d=Y.rank()
    for i,Z in enumerate(C):
        if Y.row_join(Z).rank()==d and any(any(Q[4+i,:])for Q in R):return False
    return True
def survive_inner(D,free):
    R=[H*Q for Q in D]if free else D
    for j,PV,PW,W0 in R0:
        X=[]
        if free==0:
            K=sp.Matrix.hstack(*[PV*Q*PW.T for Q in R]).columnspace()
            for u in range(4):
                for v in K:
                    t=sp.zeros(12,1);t[3*u:3*u+3,:]=v;X.append(t)
        elif free==2:
            for Q in R:
                T=Q*PV.T
                X.append(T[:4,:].reshape(12,1))
                for b in T[4:,:].T.columnspace():
                    for u in range(4):
                        t=sp.zeros(12,1);t[3*u:3*u+3,:]=b;X.append(t)
        else:
            for Q in R:
                T=Q*PW.T
                if any(T[4:,:]):X.append(sp.eye(12));break
                for u in T[:4,:].columnspace():
                    for v in range(3):
                        t=sp.zeros(4,3);t[:,v]=u;X.append(t.reshape(12,1))
        E=sp.Matrix.hstack(*X)if X else sp.zeros(12,0)
        if W0.row_join(E).rank()==7+E.rank():
            return dict(j=j,extension_dimension=E.rank())
    return None
def prove(S):
    N=[compact(S,k)for k in range(3)];seen=0
    for b,(P,Q) in enumerate(N):
        if Q.cols!=a.q:continue
        for c in range(3):
            if c==b:continue
            u=3-b-c;PU,QU=N[u];PC,QC=N[c];dim=PU.cols
            for mask in range(1,32):
                if time.monotonic()>deadline:return None,seen
                K=[j for j in range(5)if mask>>j&1];J=[j for j in range(5)if not mask>>j&1]
                CK=QC[K,:];CU=PC[K,:]
                if CK.row_join(CU).rank()!=CK.rank():continue
                M=ns(QU.T).T;L=PU.T*M.T;X=L.columnspace()
                if not X:continue
                # A projected a-mode helper list in the smallest possible intrinsic span.
                A0=sp.Matrix.hstack(*X);Gamma=A0.gauss_jordan_solve(L)[0]
                M0=M.col_join(sp.Matrix([[int(j==t)for j in range(5)]for t in J])) if J else M
                C0=Gamma.T.col_join(sp.zeros(len(J),len(X)))
                B0=Lin(M0,C0)
                if B0 is None:continue
                F0=ns(M0);n=18-a.q
                for trial in range(a.trials if F0.cols else 1):
                    B1=B0 if not trial else B0+F0*sp.Matrix(F0.cols,len(X),[rng.randrange(-2,3)for _ in range(F0.cols*len(X))])
                    assert M0*B1==C0
                    E=sp.Matrix.vstack(*[Q.T*sp.diag(*list(B1[:,i]))*QC for i in range(len(X))])
                    H0=ns(E);seen+=1
                    if H0.cols<5-a.q:continue
                    Z=[]
                    for v in H0.columnspace():
                        W=A0*B1.T*sp.diag(*list(QC*v))*P
                        if u>b:W=W.T
                        Z.append(W)
                    Y=sp.Matrix.hstack(*[W.reshape(W.rows*W.cols,1)for W in Z]);_,L=Y.rref()
                    if len(L)<5-a.q:continue
                    D=[Z[i]for i in L[:5-a.q]]
                    if not lift_outer(D,c):continue
                    why=survive_inner(D,c)
                    if why:
                        return dict(helpers=S,b=b,a=u,c=c,q=a.q,marks=len(D),kill=K,
                            factors_projected=(B1*A0.T).tolist(),ell_basis=[list(H0[:,j])for j in L[:5-a.q]],
                            paired_matrices=[X.tolist()for X in D],proof=why),seen
    return None,seen
F=json.load(open('FMM-A930-rational-widthfive-exact-batch.json'))['open']
closedHorn={tuple(z['helpers'])for z in json.load(open('FMM-A928-widthfive-rational-batch-horn.json'))['result']['horn_closed']}
M={tuple(z['helpers'])for f in glob.glob('FMM-A931-rational-widthfive-multi-mark-offset*.json')for z in json.load(open(f))if z['evidence']}
D={tuple(z['helpers'])for z in json.load(open('FMM-A933-primitive-helper-packets-and-direct-sums.json'))['results']if z['combined_closed']}
R=Path('FMM-A935-widthfive-fast-horn.json')
if R.exists(): closedHorn|={tuple(z['helpers'])for z in json.loads(R.read_text())if z['closed']}
cand=sorted((z for z in F if tuple(z['helpers']) not in closedHorn|M|D and a.q in z['quotient_ranks']),
            key=lambda z:(max(z['quotient_ranks']),z['helpers']))
out=[]
for d in cand[a.offset:]:
    if time.monotonic()>deadline:break
    z,s=prove(d['helpers'])
    print(d['helpers'],d['quotient_ranks'],'tested sections',s,'closed',bool(z),flush=True)
    out.append(dict(helpers=d['helpers'],tested=s,evidence=z,complete=time.monotonic()<=deadline))
with Path(f'FMM-A937-widthfive-general-marked-spaces-q{a.q}-offset{a.offset}-corrected.json').open('x')as file:
    json.dump(out,file,indent=2,default=str);file.write('\n')
print('TOTAL',len(out),sum(bool(z['evidence'])for z in out),flush=True)
