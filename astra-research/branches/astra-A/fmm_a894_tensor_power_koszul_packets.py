"""Upper bound savings in tied four-cell packets using exact modular Koszul ranks."""
import argparse,collections,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import flint
p=argparse.ArgumentParser();p.add_argument('source',type=int);p.add_argument('--max',type=int,default=5)
p.add_argument('--seconds',type=int,default=55);p.add_argument('--trials',type=int,default=7);a=p.parse_args()
F=json.load(open(f'FMM-A892-quad-common-seed{a.source}-local-model.json'))['template']
F=[[[Q(x)for x in v]for v in F[k]]for k in 'uvw']
census=Path(f'FMM-A893-joint-template-packet-census-source{a.source}.json')
if census.exists():
    G=json.loads(census.read_text())
else:
    def clr(v):
        d=math.lcm(*(x.denominator for x in v))
        return [int(x*d)for x in v]
    L=[[clr(v)for v in T]for T in F];G=[]
    for h in range(2,a.max+1):
        W=[]
        for J in itertools.combinations(range(15),h):
            U=flint.fmpz_mat([L[0][j]for j in J]).rank()
            if U==h:continue
            R=flint.fmpz_mat([L[2][j]for j in J]).rank()
            if R==h:continue
            V=flint.fmpz_mat([L[1][j]for j in J]).rank()
            W.append(dict(slots=J,linear=[U,V,R]))
        G.append(dict(h=h,candidates=W))
P=101;rng=random.Random(599904)
def mod(x):return x.numerator*pow(x.denominator,-1,P)%P
def compact(t,J):
    # A pivot selection only; it is a linear restriction (every certificate is lower-safe).
    R=flint.fmpq_mat([[str(z)for z in F[t][j]]for j in J])
    B,r=R.rref()
    L=[next(j for j in range(R.ncols())if B[i,j])for i in range(r)]
    return [[F[t][i][l]for l in L]for i in J]
shapes={}
def shape(d,w):
    if (d,w) in shapes:return shapes[d,w]
    U=list(itertools.combinations(range(d),w));V=list(itertools.combinations(range(d),w+1))
    I={v:i for i,v in enumerate(V)}
    R=[(I[tuple(sorted(S+(j,)))],i,j,(-1)**sum(k<j for k in S))for i,S in enumerate(U)for j in range(d)if j not in S]
    ans=(len(U),len(V),R);shapes[d,w]=ans;return ans
def kosz(A,v,d,w,rational=False):
    a,b,c=A;du,dw=len(a[0]),len(c[0]);f,g,E=shape(d,w)
    z=Q(0) if rational else 0
    M=[[z]*(dw*f)for _ in range(du*g)]
    for x,y,i,s in E:
        for i0,j in itertools.product(range(du),range(dw)):
            M[x*du+i0][y*dw+j]=s*sum(a[k][i0]*v[k][i]*c[k][j]for k in range(len(a)))
    if rational:return flint.fmpq_mat([[str(z)for z in row]for row in M]).rref()[1]
    return flint.nmod_mat([[x%P for x in row]for row in M],P).rank()
def project(B,Z):
    return [[sum(x*y for x,y in zip(v,s))for s in Z]for v in B]
t0=time.monotonic();out=[]
for W in G:
    h=W['h']
    if h>a.max:break
    for I in W['candidates']:
        if time.monotonic()-t0>=a.seconds:break
        J=I['slots'];R=[compact(k,J)for k in range(3)];A=[[[mod(x)for x in v]for v in k]for k in R]
        du,dv,dw=I['linear'];best=None;hit=False
        for d in [3,5,7,4,6]:
            if d>dv:continue
            for w in sorted(range(1,d-1),key=lambda w:abs(2*w+1-d)):
                f,g,_=shape(d,w);b=math.comb(d-1,w)
                if 4*min(dw*f,du*g)<=(4*h-1)*b: continue
                for it in range(1 if d==dv else a.trials):
                    Z=[[int(i==j)for j in range(dv)]for i in range(d)] if d==dv else [[rng.randrange(-2,3)for j in range(dv)]for i in range(d)]
                    v=project(A[1],Z);r=kosz(A,v,d,w)
                    if best is None or r*best[1]>best[0]*b:
                        best=(r,b,d,w,Z)
                    if 4*r>(4*h-1)*b:
                        hit=True;break
                if hit:break
            if hit:break
        if hit:
            r,b,d,w,Z=best
            # Verify first and every 20th passing local case independently in Q;
            # all cases already certified by nonzero minors in F_101.
            reevaluated = not len(out)%20
            if reevaluated:assert kosz(R,project(R[1],Z),d,w,True)>=r
        else:reevaluated=False
        out.append(dict(h=h,slots=J,linear=I['linear'],best=best,closed=hit,rational_replay=reevaluated))
    X=[x for x in out if x['h']==h]
    print(h,len(X),'/',len(W['candidates']),'closed',sum(x['closed']for x in X),'unresolved',
          dict(collections.Counter(tuple(x['linear'])for x in X if not x['closed'])),flush=True)
    if time.monotonic()-t0>=a.seconds:break
with Path(f'FMM-A894-tensor-power-koszul-packets-source{a.source}-h{a.max}.json').open('x')as f:
    json.dump(out,f,separators=(',',':'));f.write('\n')
