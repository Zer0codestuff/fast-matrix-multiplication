"""Exact independently reachable paired directions, with quotient matroid splitting."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--ax',type=int,default=1);p.add_argument('--offset',type=int,default=0);p.add_argument('--flats',type=int,default=22000);a=p.parse_args();a.limit=1
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a962_joint_same_axis_group_contacts.py').read_text();exec(s[s.index("s=Path('fmm_a951"):s.index('E=json.load')])
raw=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text()
exec(raw[raw.index('def expand('):raw.index('def compact(')].replace('def expand(', 'def expand_phys('))
s=Path('fmm_a993_widthsix_joined_affine_deformations.py').read_text()
exec(s[s.index('def lift20('):s.index('def iprim(')].replace('FMM-A993-Q-full','FMM-A1096-Q-full'))
def ints(v):
    D=math.lcm(*(int(sp.denom(x))for x in v));z=[int(x*D)for x in v];g=math.gcd(*z)
    return tuple(x//(g if next(x for x in z if x)>0 else -g)for x in z)
def st(z,d):return sp.Matrix.hstack(*z)if z else sp.zeros(d,0)
def rr(M):return tuple(tuple(v)for v in M.T.rref()[0].tolist()if any(v))
def mm_rank(M):
    return flint.fmpq_mat([[str(z)for z in row]for row in M.tolist()]).rref()[1]
def flat_search(T,ax,Bs):
    u,v=[k for k in range(3)if k!=ax];b=len(T[0][u])*len(T[0][v])
    U=list(dict.fromkeys([(ints(q[u]),ints(q[v]))for q in T]+Bs))
    P=st([(vec(x)*vec(y).T).reshape(b,1)for x,y in U],b)
    Y=sum(((vec(q[u])*vec(q[v]).T).reshape(b,1)*vec(q[ax]).T*sp.Rational(q[3])for q in T),sp.zeros(b,len(T[0][ax])))
    B=st(P.columnspace(),b);X=B.gauss_jordan_solve(P)[0];Y=B.gauss_jordan_solve(Y)[0];S=st(Y.columnspace(),X.rows)
    N=st(S.T.nullspace(),S.rows).T;Q=N*X
    r=X.rows;s0=S.cols;budget=len(T)-1-s0
    assert Q.rows==r-s0 and Q.rank()==Q.rows
    j0=list(Q.rref()[1]);R=Q[:,j0].inv()*Q
    parent=list(range(R.rows))
    def root(i):
        while parent[i]!=i:i=parent[i]
        return i
    J0=[]
    for j in range(R.cols):
        k=[i for i in range(R.rows)if R[i,j]]
        J0.append(k)
        for i in k[1:]:parent[root(i)]=root(k[0])
    groups=collections.defaultdict(list);zero=[]
    for j,k in enumerate(J0):
        if k:groups[root(k[0])].append(j)
        else:zero.append(j)
    # Different enumeration: maximal affordable quotient flats only.
    L=[ints(Q[:,j])if any(Q[:,j])else (0,)*Q.rows for j in range(Q.cols)]
    V0=sorted(set(x for x in L if any(x)));visited=set();n0=0;bad=0;maxrank=0
    complete=True
    for J0 in itertools.combinations(V0,budget):
        if time.monotonic()>deadline:complete=False;break
        n0+=1
        M=flint.fmpz_mat(J0);K,r0=M.nullspace()
        if r0!=Q.rows-budget:bad+=1;continue
        N0=[tuple(int(K[i,j])for i in range(Q.rows))for j in range(r0)]
        K0=tuple(j for j,w in enumerate(L)if all(sum(x*y for x,y in zip(w,v))==0 for v in N0))
        if K0 in visited:continue
        visited.add(K0)
        if len(K0)<s0:continue
        A=X[:,list(K0)];r=mm_rank(A)
        maxrank=max(r,maxrank)
        if r<s0 or mm_rank(A.row_join(S))!=r:continue
        assert r<len(T)
        J=list(A.rref()[1]);Y0=A[:,J].gauss_jordan_solve(Y)[0];out0=[]
        for i,j in enumerate(J):
            if not any(Y0[i,:]):continue
            t=[None]*3;t[u],t[v]=U[K0[j]];t[ax]=bt(Y0[i,:]);out0.append(prim(t))
        assert expand(out0)==expand(T);return out0,dict(combinations=n0,dependent=bad,maximal_flats=len(visited),complete=False)
    return None,dict(combinations=n0,dependent=bad,maximal_flats=len(visited),complete=complete,rank_max=maxrank,
                     bank=len(U),slice_rank=s0,quotient_rank=Q.rows,budget=budget)
old=[z for f in glob.glob('FMM-A993-widthsix-affine-deformations-offset*.json')for z in json.load(open(f))['results']if z['seed']]
new=[z for f in glob.glob('FMM-A107[27]-alternating-rational-pairspan-offset*.json')for z in json.load(open(f))if z['seed']]
assert len(old)>=2 and len(new)==2
h=sorted(set(itertools.chain(*[z['helpers']for z in new])))
assert h==[17,236,242,243,245,248,249]
S=I+h;J0=[list(sp.Matrix([F[k][i]for i in S]).rref()[1])for k in 'uvw']
u,v=[k for k in range(3)if k!=a.ax]
T=tuple(prim(q)for q in compact(S));Y=expand(T)
extra=[];pool=[]
for z in old+new:
    if not set(z['helpers'])<set(h):continue
    M=json.load(open(z['seed']))
    Z=[tuple(tuple(Q(M[k][i][j])for j in J)for k,J in zip('uvw',J0))for i in range(293,313)]
    Z+= [tuple(tuple(Q(F[k][i][j])for j in J)for k,J in zip('uvw',J0))for i in h if i not in z['helpers']]
    assert len(Z)==21 and expand(tuple(prim(q)for q in Z))==Y
    extra.extend((ints(t[u]),ints(t[v]))for t in Z)
    pool.append(z['seed'])
V,stats=flat_search(T,a.ax,extra)
winner=lift20(V,S,f'cross-packet-{a.ax}') if V is not None else None
out=dict(helpers=h,axis=a.ax,stats=stats,witness=winner,seeds=pool)
print(out,flush=True)
with Path(f'FMM-A1096-cross-packet-matroid-{a.ax}.json').open('x')as file:json.dump(out,file,indent=2);file.write('\n')
