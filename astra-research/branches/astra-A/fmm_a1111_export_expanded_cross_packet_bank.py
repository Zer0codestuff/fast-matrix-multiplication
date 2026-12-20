"""Exact independently reachable paired directions, with quotient matroid splitting."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--ax',type=int,default=1);p.add_argument('--offset',type=int,default=0);p.add_argument('--flats',type=int,default=22000);a=p.parse_args();a.limit=1;a.width=5
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a962_joint_same_axis_group_contacts.py').read_text();exec(s[s.index("s=Path('fmm_a951"):s.index('E=json.load')])
raw=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text()
exec(raw[raw.index('def expand('):raw.index('def compact(')].replace('def expand(', 'def expand_phys('))
s=Path('fmm_a993_widthsix_joined_affine_deformations.py').read_text()
exec(s[s.index('def lift20('):s.index('def iprim(')].replace('FMM-A993-Q-full','FMM-A1111-Q-full'))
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
    order=sorted(groups.values(),key=lambda g:(len(g),g[0]))
    def reward(J):
        if not J:return sp.zeros(s0,0)
        K=st(R[:,J].nullspace(),len(J));return st(S.gauss_jordan_solve(X[:,J]*K)[0].columnspace(),s0)
    def lift(J):
        T0=X[:,J];j=list(T0.rref()[1]);Z=T0[:,j].gauss_jordan_solve(Y)[0];A=[]
        for i,k in enumerate(j):
            if not any(Z[i,:]):continue
            t=[None]*3;t[u],t[v]=U[J[k]];t[ax]=bt(Z[i,:]);A.append(prim(t))
        assert expand(A)==expand(T) and len(A)<len(T)
        return A
    R0=reward(zero);dp={rr(R0):(0,R0,zero)};stats=dict(columns=len(U),rank=r,slice_rank=s0,budget=budget,zero=len(zero),
        components=[],dp=[len(dp)],complete=True)
    print('LAYOUT',ax,len(U),r,s0,budget,[(len(Z),int(R[:,Z].rank()))for Z in order],flush=True)
    for G in order:
        if time.monotonic()>deadline:stats['complete']=False;break
        j=[i for i in range(R.rows)if any(R[i,G])];W=R[j,G];rq=W.rows
        assert rq==W.rank()
        c=collections.defaultdict(list)
        for k in range(W.cols):c[ints(W[:,k])].append(G[k])
        Wv=list(c);C=st([sp.Matrix(x)for x in Wv],rq)
        # Work with exact rational flats of the quotient point configuration.
        pending=collections.deque([(0,tuple(),tuple())]);visited={tuple()};pool={tuple():(0,sp.zeros(s0,0),[])}
        st0=dict(quotient_dim=rq,directions=len(Wv),atoms=len(G),visited=1,positive=0,complete=True)
        while pending:
            if time.monotonic()>deadline or len(visited)>a.flats:st0['complete']=stats['complete']=False;break
            rk0,base,closure=pending.popleft()
            if closure:
                j1=sorted(k for i in closure for k in c[Wv[i]])
                # Only a dependence can contribute in target; if zero, skip solve.
                if len(j1)>rk0:
                    R1=reward(j1)
                    if R1.cols:
                        k=rr(R1)
                        if k not in pool or pool[k][0]>rk0:pool[k]=(rk0,R1,j1)
                        if rk0<=budget and R0.row_join(R1).rank()==s0:
                            stats['components'].append(st0);return lift(zero+j1),stats
            if rk0>=min(budget,rq):continue
            skip=set(closure)
            for i in range(base[-1]+1 if base else 0,len(Wv)):
                if i in skip:continue
                q=base+(i,);M=flint.fmpz_mat([Wv[h]for h in q]);N0,nn=M.nullspace()
                if not nn:cl=tuple(range(len(Wv)))
                else:
                    v0=[tuple(int(N0[h,k])for h in range(rq))for k in range(nn)]
                    cl=tuple(k for k,w in enumerate(Wv)if all(sum(x*y for x,y in zip(w,v))==0 for v in v0))
                if min(set(cl)-skip)!=i or cl in visited:continue
                visited.add(cl);pending.append((rk0+1,q,cl))
        st0['visited']=len(visited);st0['positive']=len(pool)-1
        stats['components'].append(st0)
        print('COMP',st0,flush=True)
        op={}
        for d0,H,J in dp.values():
          for d1,P,K in pool.values():
            if time.monotonic()>deadline:stats['complete']=False;break
            cost=d0+d1
            if cost>budget:continue
            H1=st(H.row_join(P).columnspace(),s0)
            if H1.cols==s0:return lift(J+K),stats
            k=rr(H1)
            if k not in op or op[k][0]>cost:op[k]=(cost,H1,J+K)
        dp=op;stats['dp'].append(len(dp))
    return None,stats
src=Path('fmm_a1051_sparse_segre_sections.py').read_text()
exec(src[src.index('def ints('):src.index('def graft(')].replace('def key(', 'def segre_key(').replace('k=key(X,Y)','k=segre_key(X,Y)'))
old=[z for f in glob.glob('FMM-A993-widthsix-affine-deformations-offset*.json')for z in json.load(open(f))['results']if z['seed']]
new=[z for f in glob.glob('FMM-A107[27]-alternating-rational-pairspan-offset*.json')for z in json.load(open(f))if z['seed']]
assert len(old)>=2 and len(new)==2
h=sorted(set(itertools.chain(*[z['helpers']for z in new])))
assert h==[17,236,242,243,245,248,249]
S=I+h;J0=[list(sp.Matrix([F[k][i]for i in S]).rref()[1])for k in 'uvw']
u,v=[k for k in range(3)if k!=a.ax]
T=tuple(prim(q)for q in compact(S));Y=expand(T)
extra=[];pool=[];seed_terms=[T]
for z in old+new:
    if not set(z['helpers'])<set(h):continue
    M=json.load(open(z['seed']))
    Z=[tuple(tuple(Q(M[k][i][j])for j in J)for k,J in zip('uvw',J0))for i in range(293,313)]
    Z+= [tuple(tuple(Q(F[k][i][j])for j in J)for k,J in zip('uvw',J0))for i in h if i not in z['helpers']]
    assert len(Z)==21 and expand(tuple(prim(q)for q in Z))==Y
    extra.extend((ints(t[u]),ints(t[v]))for t in Z)
    pool.append(z['seed']);seed_terms.append(tuple(prim(q)for q in Z))
bank_sources=[];final_deadline=deadline
for X0 in seed_terms:
    deadline=min(final_deadline,time.monotonic()+7.0)
    extras,stats=paired(X0,a.ax);extra.extend(extras);bank_sources.append(stats)
    print('SECTIONS',stats,len(extras),flush=True)
deadline=final_deadline
bank=list(dict.fromkeys([(ints(q[u]),ints(q[v]))for q in T]+extra))
d0=len(T[0][u])*len(T[0][v])
P=st([(vec(x)*vec(y).T).reshape(d0,1)for x,y in bank],d0)
Y=sum(((vec(q[u])*vec(q[v]).T).reshape(d0,1)*vec(q[a.ax]).T*sp.Rational(q[3])for q in T),sp.zeros(d0,len(T[0][a.ax])))
B=st(P.columnspace(),d0);X=B.gauss_jordan_solve(P)[0];Y=B.gauss_jordan_solve(Y)[0];Yb=st(Y.columnspace(),X.rows)
N=st(Yb.T.nullspace(),Yb.rows).T;Q=N*X
r=X.rows;s0=Yb.cols;budget=len(T)-1-s0
L=[ints(Q[:,j])if any(Q[:,j])else (0,)*Q.rows for j in range(Q.cols)]
Wv=sorted(set(x for x in L if any(x)))
mult=[sum(x==w for x in L)for w in Wv];zero=sum(not any(x)for x in L)
def ss(M):return [[str(x)for x in y]for y in M.tolist()]
d=dict(helpers=h,axis=a.ax,slice_rank=s0,quotient_rank=Q.rows,target=len(T)-1,budget=budget,bank=bank,
       quotient_rows=L,quotient_classes=Wv,cohort_weights=mult,free_zero=zero,bank_coordinates=ss(X),target_coordinates=ss(Y))
with Path(f'FMM-A1111-expanded-cross-packet-bank-{a.ax}.json').open('x')as file:json.dump(d,file,separators=(',',':'));file.write('\n')
with Path(f'FMM-A1111-expanded-cross-packet-bank-{a.ax}.in').open('x')as file:
    print(len(Wv),Q.rows,budget,len(T)-1-zero,file=file)
    for w,t in zip(Wv,mult):print(t,*w,file=file)
print(h,'axis',a.ax,'bank',len(bank),'ambient',r,'slice',s0,'quotient',Q.rows,'zero',zero,'directions',len(Wv),flush=True)
