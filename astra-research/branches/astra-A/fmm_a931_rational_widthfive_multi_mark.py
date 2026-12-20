"""One/two marked columns with shared factor; bounded exact reciprocal search."""
import argparse,collections,itertools,json,math,time,random
from pathlib import Path
import sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80)
p.add_argument('--offset',type=int,default=0);p.add_argument('--limit',type=int,default=100)
p.add_argument('--trials',type=int,default=20);opt=p.parse_args()
deadline=time.monotonic()+opt.seconds
S=Path('fmm_a854_rational_shift_contact_one_exception.py').read_text().split("data=json.load")[0]
S=S.replace("I=json.load", "if 'uvw' not in O:O['uvw']=[O[k]for k in 'uvw']\nI=json.load",1)
exec(S,globals()) # produces H,L,R0, outer factors A/B, and native pivots.
BaseN=[sp.Matrix([O['uvw'[k]][i]for i in I]).rref()[0][:len(piv[k]),:]for k in range(3)]
QL=[]
for k in range(3):
    R=sp.Matrix(O['uvw'[k]])
    QL.append(R-R[:,list(piv[k])]*BaseN[k])
def compact(S,k):
    Q=QL[k][list(S),:];_,P=Q.rref()
    return sp.Matrix([O['uvw'[k]][i]for i in S])[:,list(piv[k])],Q[:,list(P)]
def ns(M):
    Z=M.nullspace();return sp.Matrix.hstack(*Z)if Z else sp.zeros(M.cols,0)
def rows(M):return (M.rref()[0])[:M.rank(),:]
def ok(M,X):return not any(M*X)
def col(X):return sp.Matrix.hstack(*X)if X else sp.zeros(0,0)
def search_g(A,B,need=None):
    """Solve A*g=0, B*recip(g)=0 projectively on bounded rational points."""
    for swap,(X,Y)in enumerate(((A,B),(B,A))):
        V=ns(X)
        if not V.cols:continue
        L=V[0,:];i=next((i for i,x in enumerate(L)if x),None)
        if i is None:continue
        P=V[:,i]/L[i]
        W=sp.Matrix.hstack(*[V[:,j]-L[j]*P for j in range(V.cols)if i!=j]) if V.cols>1 else sp.zeros(V.rows,0)
        if any(all(not q for q in P[j,:])and all(not q for q in W[j,:])for j in range(V.rows)):continue
        vals=(0,1,-1,2,-2,sp.Rational(1,2),sp.Rational(-1,2))
        seq=sorted(itertools.product(vals,repeat=W.cols),key=lambda T:sum(bool(x)for x in T))
        for t in seq[:opt.trials]:
            v=P+W*sp.Matrix(W.cols,1,t)
            if any(not x for x in v):continue
            u=v.applyfunc(lambda q:1/q)
            if not ok(Y,u):continue
            g=u if swap else v
            if need is not None and not any(need*g):continue
            return g
    return None
def universal(a0,ap,B0,bp):
    """Prove rank>=14 for every shift with these fixed factor spaces."""
    dp=3-ap-bp;s=B0.cols;K=[None,None,None];K[ap]=a0;K[bp]=B0
    z=[None if X is None else X for X in K];outer=True
    eu=[H*X for X in ([a0]*s if ap==0 else [B0[:,j]for j in range(s)])]if dp!=0 else []
    if dp in (1,2):
        t=3-dp;P=K[t]
        Q=A if t==1 else B
        for i,v in enumerate(Q):
            if P.row_join(v).rank()==P.rank() and any(x[4+i] for x in eu):
                outer=False;break
    else:
        L0=sp.Matrix.hstack(*[(A[i]*B[i].T).reshape(72,1)for i in range(7)])
        M=sp.Matrix.hstack(*[(K[1][:,i]*K[2][:,j].T).reshape(72,1)
                   for i in range(K[1].cols)for j in range(K[2].cols)])
        outer=(L0.row_join(M).rank()==7+M.rank())
    if not outer:return None
    for j,PV,PW,W0 in R0:
        if K[1] is not None and not any(PV*K[1]):return dict(outer_safe=True,inner='all V killed',j=j)
        if K[2] is not None and not any(PW*K[2]):return dict(outer_safe=True,inner='all W killed',j=j)
        L1=[]
        if K[1] is not None:
            R=PV*K[1]
            for t in range(4):
                M=sp.zeros(12,R.cols);M[3*t:3*(t+1),:]=R
                L1.append(M)
        if L1:
            Q=sp.Matrix.hstack(*L1)
            if W0.row_join(Q).rank()==7+Q.rank():return dict(outer_safe=True,inner='disjoint paired extension',j=j)
    return None
old=json.load(open('FMM-A855-final-rational-exception-linear-death.json'))
E0=[srow(x,piv[k])for k,x in enumerate(old['contact'])]+[sp.Matrix(old['exception']['compact_shift']).applyfunc(sp.Rational)]
def exceptional_close(A0,ap,B0,bp):
    if B0.cols!=1:return None
    def reconstruct(v,k):
        P=sp.Matrix([O['uvw'[k]][i]for i in I]).T
        C=P[list(piv[k]),:]
        y=C.gauss_jordan_solve(v)[0];y=y.subs({x:0 for x in y.free_symbols});return P*y
    k=tuple(sorted((ap,bp)))
    X={ap:reconstruct(A0,ap),bp:reconstruct(B0,bp)}
    R=obstruction(k,X[k[0]],X[k[1]])
    if R is None:return None
    if R['exception'] is None:return R
    d=R['exception']['shift_axis'];Y={ap:A0,bp:B0,d:sp.Matrix(R['exception']['compact_shift'])}
    scales=[]
    for i,Z in enumerate(E0):
        j=next(j for j,x in enumerate(Z)if x);s=Y[i][j]/Z[j]
        if Y[i]!=s*Z:return None
        scales.append(s)
    if sp.prod(scales)!=1:return None
    return dict(obstruction=R,exception_A855_scale=scales)
def contacts(S):
    N=[compact(S,k)for k in range(3)]
    nr=0
    for bp,(Pb,Qb) in enumerate(N):
        q=Qb.cols
        if q not in (3,4):continue
        Z=ns(Qb.T);B0=Pb.T*Z
        n=Z.cols
        if B0.rank()!=n:continue
        J=[j for j in range(5) if any(Z[j,:])]
        for ap in range(3):
            if ap==bp:continue
            cp=3-ap-bp;PA,QA=N[ap];PC,QC=N[cp]
            for L0 in range(32):
                if time.monotonic()>=deadline:return None,nr
                K=[j for j in range(5)if L0>>j&1]
                if not set(J).issubset(K):continue
                QK=QC[K,:];PK=PC[K,:]
                LC=ns(QK.T).T
                if any(LC*PK):continue
                KC=sp.zeros(0,len(J))
                if LC.rows:
                    KC=sp.Matrix([[LC[t,K.index(j)]*Z[j,i]for j in J]for i in range(n)for t in range(LC.rows)])
                M=J+[j for j in range(5)if j not in K]
                RA=ns(QA[M,:].T).T;Q0=PA[M,:].T*RA.T
                Rk=Q0.rank()
                if Rk>1:continue
                LA=RA[:,:len(J)]
                if Rk:
                    t=next(i for i in range(Q0.cols)if any(Q0[:,i]));u=Q0[:,t]
                    i=next(i for i,x in enumerate(u)if x);coef=Q0[i,:].T/u[i]
                    G=ns(coef.T).T*LA
                    g=search_g(G,KC,need=LA)
                    if g is None:continue
                    a0=[u/(LA*g)[t]]
                else:
                    g=search_g(LA,KC)
                    if g is None:continue
                    a0=[sp.eye(len(piv[ap]))[:,j]for j in range(len(piv[ap]))]
                for a1 in a0:
                    assert Q0==a1*(LA*g).T
                    assert ok(KC,g.applyfunc(lambda q:1/q))
                    nr+=1
                    why=universal(a1,ap,B0,bp)
                    if why is None:why=exceptional_close(a1,ap,B0,bp)
                    if why:
                        return dict(helpers=S,mode=bp,quotient=q,marks=n,axis_a=ap,axis_c=cp,
                                    support_J=J,kill_K=K,g=list(g),a0=list(a1),B0=B0.tolist(),
                                    why=why,LA=LA.tolist(),Q0=Q0.tolist(),KC=KC.tolist(),Z=Z.tolist()),nr
    return None,nr
F=json.load(open('FMM-A930-rational-widthfive-exact-batch.json'))['open']
Old=json.load(open('FMM-A928-widthfive-rational-batch-horn.json'))['result']
known={tuple(z['helpers'])for z in Old['horn_closed']}
candidates=sorted((z for z in F if tuple(z['helpers'])not in known),key=lambda y:(max(y['quotient_ranks']),tuple(y['helpers'])))
out=[]
for ix,item in enumerate(candidates[opt.offset:opt.offset+opt.limit],start=opt.offset):
    if time.monotonic()>=deadline:break
    S=item['helpers'];why,n=contacts(S)
    print(ix,S,item['quotient_ranks'],'contacts',n,'closed',bool(why),flush=True)
    out.append(dict(i=ix,helpers=S,evidence=why,contacts=n,complete=time.monotonic()<deadline))
with Path(f'FMM-A931-rational-widthfive-multi-mark-offset{opt.offset}.json').open('x')as file:
    json.dump(out,file,indent=2,default=str);file.write('\n')
print('TOTAL',len(out),sum(bool(x['evidence'])for x in out),flush=True)
