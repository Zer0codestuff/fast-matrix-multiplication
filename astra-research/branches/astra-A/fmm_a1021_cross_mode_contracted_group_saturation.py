"""Cross-axis contractions count each fixed middle-line group only once."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint,sympy as sp,z3
p=argparse.ArgumentParser();p.add_argument('--offset',type=int,default=0);p.add_argument('--limit',type=int,default=10)
p.add_argument('--seconds',type=int,default=75);p.add_argument('--trials',type=int,default=1200)
p.add_argument('--tag',required=True);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
s=Path('fmm_a974_two_external_cocircuit_occupancy.py').read_text();exec(s[s.index('def rk('):s.index('def run(')])
D0={tuple(z['helpers']):z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))}
C=json.load(open('FMM-A1015-visible-exterior-branches-offset0.json'))
P={(tuple(z['helpers']),tuple(z['profile']),tuple(z['visible_distribution'])):z
   for f in glob.glob('FMM-A1020-fast-joint-middle-direction-*.json')for z in json.load(open(f))}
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
    dims=[len(k)for k in T[0]];VQ=st([read(q)for q in H[tuple(h),tuple(m)]['quotient_functionals']],dims[1]).T
    X=[np.array(A,dtype=np.int64)for A in zip(*T)]
    A={j:[read(B[0]),sp.Matrix(L[j]),read(B[1])]for k,B in e['native_bases'].items()for j in [int(k)]}
    for i,B in enumerate(e['external_bases']):A[n+i]=list(map(read,B))
    Z=P.get((tuple(h),tuple(m),tuple(e['visible_distribution'])))
    if Z:
        if Z['proof']is not None:return dict(helpers=h,profile=m,visible_distribution=e['visible_distribution'],skipped='prior proof')
        A={int(j):list(map(read,x))for j,x in Z['final'].items()}
    in0={j:list(z)for j,z in A.items()}
    J=list(A);meta=[];proof=None;counts=collections.Counter();used=[set()for _ in range(3)]
    def test(k,f):
        nonlocal proof
        if not any(f):return False
        f=prim(f)
        if f in used[k]:return False
        used[k].add(f);counts['probes']+=1
        H0=sp.Matrix([f])
        active=[j for j,T in A.items()if any(H0*T[k])]
        other=[p for p in range(3)if p!=k]
        mod=np.einsum('i,ij,ik->jk',(X[k]@np.array([t%101 for t in f],dtype=np.int64))%101,X[other[0]],X[other[1]],optimize=True)%101
        r=flint.nmod_mat(mod.tolist(),101).rank();cap=len(active)
        if r>cap:
            proof=dict(reason='cross-mode-group-rank',axis=k,contraction=f,rank=r,cap=cap,active=active);return True
        if r<cap:return False
        exact=[sum(x*y for x,y in zip(t[k],f))for t in T]
        M=sp.zeros(dims[other[0]],dims[other[1]])
        for t,c in zip(T,exact):
            if c:M+=c*sp.Matrix(t[other[0]])*sp.Matrix(t[other[1]]).T
        S=[st(t.columnspace(),t.rows)for t in (M,M.T)]
        meta.append(dict(axis=k,contraction=f,rank_lower=r,cap=cap,active=active));counts['tight']+=1
        for j in active:
            for t,side in enumerate(other):
                expected=1 if j>=n or side==1 else m[j]
                if j<n and m[j]>1 and side!=1:continue
                B=A[j][side];W=meet(B,S[t]);A[j][side]=W
                if W.cols<expected:
                    proof=dict(reason='cross-mode-group-factor',group=j,axis=side,dimension=W.cols,record=len(meta)-1);return True
                if j>=n and e['external_modes'][j-n]=='visible'and side==1 and not any(VQ*W):
                    proof=dict(reason='visible-became-invisible',group=j,record=len(meta)-1);return True
                if W.cols<B.cols:counts['confinements']+=1
        return False
    for _ in range(2):
        for k in (0,2):
            N=dims[k];I0=sp.eye(N);L=[list(I0[:,i])for i in range(N)]
            L.extend([list(I0[:,i]+w*I0[:,j])for i,j in itertools.combinations(range(N),2)for w in (-1,1)])
            J0=sorted(J,key=lambda j:(A[j][k].cols,j))
            for i in range(min(25,len(J0))):
                G=A[J0[i]][k]
                if G.cols<N:
                    L.extend([list(x)for x in G.T.nullspace()])
            for q in range(a.trials):
                if time.monotonic()>deadline or proof:break
                if q<len(L):f=L[q]
                else:
                    cap=rng.randrange(1,min(11,len(J0)));Q0=rng.sample(J0,cap)
                    W=sp.Matrix.hstack(*[A[j][k]for j in Q0])
                    V=W.T.nullspace()
                    if not V:continue
                    f=list(sum((rng.choice((0,-1,1))*x for x in V),sp.zeros(N,1)))
                if test(k,f):break
            if proof or time.monotonic()>deadline:break
        if proof or time.monotonic()>deadline:break
    print(h,m,e['visible_distribution'],dict(counts),proof,flush=True)
    return dict(helpers=h,profile=m,visible_distribution=e['visible_distribution'],counts=dict(counts),proof=proof,
                initial={str(j):[record(v)for v in z]for j,z in in0.items()},records=meta,final={str(j):[record(v)for v in z]for j,z in A.items()})
out=[]
for e in [z for z in C if z['exclusion']is None][:a.limit]:
    if time.monotonic()>deadline:break
    out.append(run(e))
with Path(f'FMM-A1021-cross-mode-group-saturation-{a.tag}.json').open('x')as file:
    json.dump(out,file,separators=(',',':'));file.write('\n')
print('TOTAL',len(out),sum(x.get('proof')is not None for x in out),flush=True)
