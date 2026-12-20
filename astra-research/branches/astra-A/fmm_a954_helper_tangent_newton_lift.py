"""Find new exact rational curve lifts from non-affine helper tangents."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--limit',type=int,default=9)
p.add_argument('--orders',type=int,default=7);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text()
a.offset=0
# Keep the time budget of this script; override the case selector with exact saved non-affine directions.
exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
E=json.load(open('FMM-A951-helper-moving-tangent-atlas-offset0.json'))['results']
G=[e for e in E if not e['linear_exact']and 'first_nontrivial_tangent'in e]
def variables(T):
    eq,vs,_,_=jacob(T,None)
    M=sorted(eq)
    J=flint.fmpz_mat([[eq[i].get(j,0)for j in range(len(vs))]for i in M])
    return M,vs,J
def pack(T,d):
    L=[[[Q(0)for x in v]for v in t]for t in T]
    for (i,k,j),x in d.items():L[i][k][j]=x
    return L
def coefficient(A,n):
    X=collections.Counter()
    for i,j,k in itertools.product(range(len(A)),repeat=3):
        if i+j+k!=n:continue
        for t in range(len(A[0])):
            Z=[[(j,x)for j,x in enumerate(A[d][t][p])if x]for p,d in enumerate((i,j,k))]
            for (p,u),(q,v),(r,w) in itertools.product(*Z):X[p,q,r]+=u*v*w
    return {i:x for i,x in X.items()if x}
def prepare(J):
    """Fixed exact pivot rows + columns; repeated solve does not rebuild rref."""
    J0=flint.fmpq_mat([[str(z)for z in row]for row in J.tolist()])
    Jt=J0.transpose();R,r=Jt.rref()
    rows=[next(j for j in range(Jt.ncols())if R[i,j])for i in range(r)]
    A=flint.fmpq_mat([[J0[i,j]for j in range(J0.ncols())]for i in rows])
    B,r1=A.rref();assert r1==r
    cols=[next(j for j in range(A.ncols())if B[i,j])for i in range(r)]
    V=flint.fmpq_mat([[J0[i,j]for j in cols]for i in rows]).inv()
    Jp=flint.fmpq_mat([[J0[i,j]for j in cols]for i in range(J0.nrows())])
    return rows,cols,V,Jp
def fit(A,maxd=3):
    R=[list(itertools.chain.from_iterable(itertools.chain.from_iterable(z)))for z in A]
    n=len(R);dim=len(R[0])
    for q in range(maxd+1):
        for p in range(max(q,1),min(n-2,4)+1):
            pairs=[(i,j)for i in range(p+1,n)for j in range(dim)
                   if R[i][j] or any(R[i-k][j]for k in range(1,q+1))]
            M=flint.fmpq_mat([[str(R[i-k][j])for k in range(1,q+1)]+[str(-R[i][j])]for i,j in pairs])
            if not pairs:x=[]
            elif not q:continue
            else:
                X,r=M.rref()
                if any(all(not X[i,k]for k in range(q))and X[i,q]for i in range(r)):continue
                x=[Q(0)]*q
                for i in range(r):
                    k=next(k for k in range(q)if X[i,k])
                    x[k]=Q(str(X[i,q]))
            d=[Q(1)]+x
            Y=[]
            for j in range(p+1):
                M=[[[sum(d[c]*A[j-c][i][k][l]for c in range(min(q,j)+1))for l in range(len(v))]
                    for k,v in enumerate(z)]for i,z in enumerate(A[0])]
                Y.append(M)
            return d,Y
    return None
def evaluate(A,x):
    return [[[sum(t**0 for t in [])+sum(x**j*W[j][k][i][l]for j in range(len(W)))for l in range(len(v))]
            for i,v in enumerate(z)]for k,z in enumerate(A[0])] if False else [
            [[sum(x**j*A[j][i][k][r]for j in range(len(A)))for r in range(len(v))]
            for k,v in enumerate(t)]for i,t in enumerate(A[0])]
out=[];saved=[]
for e in G[:a.limit]:
    if time.monotonic()>deadline:break
    h=e['helpers'];J=I+h;T=compact(J);d={tuple(k):Q(x)for k,x in e['first_nontrivial_tangent']}
    M,vs,L=variables(T);Mi=set(M)
    X=[T,pack(T,d)];status='budget';prep=None
    for n in range(2,a.orders+1):
        if time.monotonic()>deadline:break
        rhs=coefficient(X,n)
        if any(k not in Mi for k in rhs):status='obstructed absent monomial';break
        if not rhs:X.append(pack(T,{}));status='extended';continue
        if prep is None:prep=prepare(L)
        rows,cols,W,Jp=prep
        R=flint.fmpq_mat([[str(-rhs.get(i,0))]for i in M])
        v=W*flint.fmpq_mat([[R[i,0]]for i in rows])
        if Jp*v!=R:status='obstructed exact consistency';break
        X.append(pack(T,{vs[j]:Q(str(v[i,0]))for i,j in enumerate(cols)if v[i,0]}))
        status='extended'
    rec=dict(helpers=h,order=len(X)-1,status=status)
    if status=='extended' and len(X)>=5:
        model=fit(X)
        if model:
            d,Y=model;r=len(Y)-1;q=len(d)-1;local=expand(T)
            okay=all(expand(evaluate(Y,Q(x)))=={k:y*sum(c*Q(x)**i for i,c in enumerate(d))**3 for k,y in local.items()
                          if y*sum(c*Q(x)**i for i,c in enumerate(d))**3}for x in range(3*max(r,q)+1))
            if okay:
                rec['verified_curve']=dict(denominator=[str(x)for x in d],factor_numerator=[
                    [[[str(x) for x in v]for v in t]for t in Y0]for Y0 in Y])
                saved.append(h)
    out.append(rec)
    print(h,'jet through',rec['order'],status,'rational curve',bool(rec.get('verified_curve')),flush=True)
with Path('FMM-A954-helper-tangent-newton-lift.json').open('x')as file:
    json.dump(out,file,separators=(',',':'));file.write('\n')
print('TOTAL','tested',len(out),'exact curves',len(saved),flush=True)
