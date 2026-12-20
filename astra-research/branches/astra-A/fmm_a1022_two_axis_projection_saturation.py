"""Use mutually conditioned cuts on middle and one physical side."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint,sympy as sp,z3
p=argparse.ArgumentParser();p.add_argument('--offset',type=int,default=0);p.add_argument('--limit',type=int,default=9)
p.add_argument('--seconds',type=int,default=75);p.add_argument('--probes',type=int,default=13000)
p.add_argument('--tag',required=True);p.add_argument('--branch-start',type=int,default=0);p.add_argument('--input',default='FMM-A1015-visible-exterior-branches-offset0.json');a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
s=Path('fmm_a974_two_external_cocircuit_occupancy.py').read_text();exec(s[s.index('def rk('):s.index('def run(')])
D0={tuple(z['helpers']):z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))}
C=json.load(open(a.input))
P={(tuple(z['helpers']),tuple(z['profile']),tuple(z['visible_distribution'])):z
   for f in glob.glob('FMM-A1020-fast-joint-middle-direction-*.json')for z in json.load(open(f))}
P1={(tuple(z['helpers']),tuple(z['profile']),tuple(z['visible_distribution'])):z
   for f in glob.glob('FMM-A1017-maximal-conditioned-projections-*.json')for z in json.load(open(f))}
H={(tuple(z['helpers']),tuple(z['profile'])):z for z in json.load(open('FMM-A1010-outside-visibility-and-pencils-offset0.json'))}
def st(V,r):
    return sp.Matrix.hstack(*V)if V else sp.zeros(r,0)
def record(M):
    return [[str(x)for x in r]for r in M.tolist()]
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def prim(v):
    D=math.lcm(*(int(sp.denom(x))for x in v));z=[int(x*D)for x in v];g=math.gcd(*z)
    return tuple(x//(g if next(x for x in z if x)>0 else -g)for x in z)
def run(e):
    m=e['profile'];h=e['helpers'];E=D0[tuple(h)];ax=E['axis'];T=compact(I+h)
    L=[tuple(x)for x in E['lines']];S={z:i for i,z in enumerate(L)};n=len(L)
    W=sp.Matrix(L);dims=[len(k)for k in T[0]]
    VQ=st([read(q)for q in H[tuple(h),tuple(m)]['quotient_functionals']],dims[1]).T
    X=[np.array(A,dtype=np.int64)for A in zip(*T)]
    A={j:[read(B[0]),sp.Matrix(L[j]),read(B[1])]for k,B in e['native_bases'].items()for j in [int(k)]}
    for i,B in enumerate(e['external_bases']):A[n+i]=list(map(read,B))
    id0=(tuple(h),tuple(m),tuple(e['visible_distribution']))
    Z=P.get(id0)if 'subchart'not in e else None
    if Z:
        if Z['proof']is not None:return dict(helpers=h,profile=m,visible_distribution=e['visible_distribution'],skipped='prior proof')
        A={int(j):list(map(read,x))for j,x in Z['final'].items()}
    in0={j:list(z)for j,z in A.items()}
    J=list(A);meta=[];proof=None;counts=collections.Counter();cuts=[]
    L0=[]
    for D in E['cuts']:
        d=dict(zip(D['J'],D['y']));L0.append(W.gauss_jordan_solve(sp.Matrix([d.get(j,0)for j in range(n)]))[0])
    PP=[st([L0[i]for i in J],dims[1]).T for r in (1,2)for J in itertools.combinations(range(len(L0)),r)]
    PP+=[read(z['projection'])for z in P1.get(id0,{}).get('tight',[])]
    C0=sorted({tuple(tuple(x)for x in w.tolist()):w for w in PP}.values(),key=lambda z:(sum(bool(any(z*T[1]))for T in A.values()),-z.rows))
    def test(k,f,P0,C,mP,seen):
        nonlocal proof
        if not any(f):return False
        f=prim(f)
        if f in seen:return False
        seen.add(f);counts['probes']+=1
        H0=sp.Matrix([f])
        active=[j for j in C if any(H0*A[j][k])and any(P0*A[j][1])]
        other=[p for p in (0,2)if p!=k][0]
        mod=np.einsum('i,pi,ij->pj',(X[k]@np.array([t%101 for t in f],dtype=np.int64))%101,mP,X[other],optimize=True)%101
        r=flint.nmod_mat(mod.tolist(),101).rank();cap=len(active)
        if r>cap:
            proof=dict(reason='two-axis-group-rank',axis=k,projection=record(P0),contraction=f,rank=r,cap=cap,active=active);return True
        if r<cap or not r:return False
        M=sp.zeros(P0.rows,dims[other])
        for t in T:
            q=sum(x*y for x,y in zip(t[k],f))
            if q:M+=q*(P0*sp.Matrix(t[1]))*sp.Matrix(t[other]).T
        S=[st(t.columnspace(),t.rows)for t in (M,M.T)]
        N=st(S[0].T.nullspace(),P0.rows)
        E0=N.T*P0
        meta.append(dict(axis=k,projection=record(P0),contraction=f,rank=r,active=active));counts['tight']+=1
        for j in active:
            for t,side in enumerate((1,other)):
                expected=1 if j>=n or side==1 else m[j]
                if j<n and m[j]>1 and side!=1:continue
                B=A[j][side]
                if t==0:
                    W=B*st((E0*B).nullspace(),B.cols)
                else:W=meet(B,S[t])
                A[j][side]=W
                if W.cols<expected:
                    proof=dict(reason='two-axis-group-factor',group=j,axis=side,dimension=W.cols,record=len(meta)-1);return True
                if j>=n and e['external_modes'][j-n]=='visible'and side==1 and not any(VQ*W):
                    proof=dict(reason='visible-became-invisible',group=j,record=len(meta)-1);return True
                if W.cols<B.cols:counts['confinements']+=1
        return False
    for Pi in C0:
        if time.monotonic()>deadline or counts['probes']>=a.probes:break
        Pi=sp.Matrix([prim(row)for row in Pi.tolist()])
        C=[j for j in J if any(Pi*A[j][1])]
        if not C:continue
        mP=(np.array([[int(t)%101 for t in row]for row in Pi.tolist()],dtype=np.int64)@X[1].T)%101
        for k in (0,2):
            N=dims[k];I0=sp.eye(N);L=[list(I0[:,i])for i in range(N)]
            J0=sorted(C,key=lambda j:(A[j][k].cols,j))
            U=[None]+J0[:min(10,len(J0))]
            for i,j in itertools.combinations(U,2):
                U1=[A[v][k]for v in [i,j]if v is not None]
                if not U1:continue
                W0=sp.Matrix.hstack(*U1)
                if W0.cols>N+2:continue
                L.extend([list(x)for x in W0.T.nullspace()])
            seen=set()
            for f in L[:90]:
                if time.monotonic()>deadline or counts['probes']>=a.probes:break
                if test(k,f,Pi,C,mP,seen):break
            if proof:break
        if proof:break
    print(h,m,e['visible_distribution'],dict(counts),proof,flush=True)
    return dict(helpers=h,profile=m,visible_distribution=e['visible_distribution'],subchart=e.get('subchart'),counts=dict(counts),proof=proof,
                initial={str(j):[record(v)for v in z]for j,z in in0.items()},records=meta,final={str(j):[record(v)for v in z]for j,z in A.items()})
out=[]
for e in [z for z in C if z['exclusion']is None][a.branch_start:a.branch_start+a.limit]:
    if time.monotonic()>deadline:break
    out.append(run(e))
with Path(f'FMM-A1022-two-axis-projection-saturation-{a.tag}.json').open('x')as file:
    json.dump(out,file,separators=(',',':'));file.write('\n')
print('TOTAL',len(out),sum(x.get('proof')is not None for x in out),flush=True)
