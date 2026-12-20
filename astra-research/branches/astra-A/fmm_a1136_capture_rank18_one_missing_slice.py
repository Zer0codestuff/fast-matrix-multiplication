"""Find the rank-18 subflats of all 29 near spaces that already capture twelve target slices."""
import argparse,collections,itertools,json,math,time
from pathlib import Path
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--limit',type=int,default=64);a=p.parse_args()
deadline=time.monotonic()+a.seconds
Z=json.load(open('FMM-A1111-expanded-cross-packet-bank-1.json'));C=json.load(open('FMM-A1126-near-affine-transverse-flats-1.json'));assert C['full_coverage']
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def write(M):return [[str(x)for x in r]for r in M.tolist()]
def rank(M):return flint.fmpq_mat([[str(z)for z in row]for row in M.tolist()]).rref()[1]
def st(M,n):return sp.Matrix.hstack(*M)if M else sp.zeros(n,0)
def signed_primitive(w):
    d=math.lcm(*(int(sp.denom(x))for x in w));u=[int(x*d)for x in w];g=math.gcd(*u)
    s=g if next(x for x in u if x)>0 else -g
    return tuple(x//s for x in u)
X,Y=map(read,(Z['bank_coordinates'],Z['target_coordinates']))
S=st(Y.columnspace(),Y.rows);assert S.cols==13
stats=collections.Counter();out=[];seen=set();complete=True
for i,P in enumerate(C['candidates']):
    if time.monotonic()>deadline or len(out)>=a.limit:complete=False;break
    R=P['bank_indices'];H=X[:,R];assert H.cols==19 and H.rank()==19
    A=st(H.T.nullspace(),H.rows).T;Q=A*S
    Q0=st(Q.nullspace(),S.cols);assert Q0.cols==12
    T=H.gauss_jordan_solve(S*Q0)[0];N=st(T.T.nullspace(),T.rows).T
    assert N.rows==7
    J=[i for i in range(X.cols)if not any(A*X[:,i])]
    V=H.gauss_jordan_solve(X[:,J])[0];W=N*V
    groups=collections.defaultdict(list);zero=[]
    for j in range(len(J)):
        x=W[:,j]
        if any(x):groups[signed_primitive(x)].append(j)
        else:zero.append(j)
    w0=list(groups);s0=set();stats['parent_flats']+=1
    for row in itertools.combinations(w0,6):
        if time.monotonic()>deadline or len(out)>=a.limit:complete=False;break
        Q0,q=flint.fmpz_mat(row).nullspace();stats['basis6_trials']+=1
        if q!=1:continue
        f=signed_primitive([int(Q0[j,0])for j in range(7)])
        if f in s0:continue
        s0.add(f);g=[j for w in w0 if not sum(x*y for x,y in zip(w,f))for j in groups[w]]
        if len(g)+len(zero)<18:continue
        K0=sorted(J[j]for j in g+zero);D=X[:,K0]
        if rank(D)!=18 or rank(D.row_join(S))!=19:continue
        p=list(D.rref()[1]);K0=[K0[j]for j in p]
        key=tuple(tuple(r)for r in X[:,K0].T.rref()[0].tolist()if any(r))
        if key in seen:continue
        seen.add(key)
        out.append(dict(parent_index=i,bank_indices=K0,rank=18,target_intersection=12,missing_slice=P['missing_slice'],missing_slice_rank=P['missing_slice_rank']))
        if len(out)==1 or len(out)%10==0:print('FOUND',len(out),dict(stats),flush=True)
d=dict(helpers=Z['helpers'],axis=1,exact=True,complete=complete,found=len(out),counts=dict(stats),candidates=out)
with Path('FMM-A1136-rank18-one-missing-slice-subflats.json').open('x')as file:json.dump(d,file,separators=(',',':'));file.write(chr(10))
print({k:v for k,v in d.items()if k!='candidates'},flush=True)
