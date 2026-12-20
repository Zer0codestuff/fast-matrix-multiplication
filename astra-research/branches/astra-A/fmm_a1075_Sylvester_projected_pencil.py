"""Remove different visible dyads on different physical axes."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint,sympy as sp,z3
p=argparse.ArgumentParser();p.add_argument('--offset',type=int,default=0);p.add_argument('--limit',type=int,default=10)
p.add_argument('--seconds',type=int,default=75);p.add_argument('--tag',required=True);p.add_argument('--input',default='FMM-A1069-second-two-invisible-subcharts.json');a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
s=Path('fmm_a974_two_external_cocircuit_occupancy.py').read_text();exec(s[s.index('def rk('):s.index('def run(')])
D0={tuple(z['helpers']):z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))}
C=json.load(open(a.input))
P={(tuple(z['helpers']),tuple(z['profile']),tuple(z['visible_distribution'])):z
   for f in glob.glob('FMM-A1020-fast-joint-middle-direction-*.json')for z in json.load(open(f))}
P1={(tuple(z['helpers']),tuple(z['profile']),tuple(z['visible_distribution'])):z
   for f in glob.glob('FMM-A1017-maximal-conditioned-projections-*.json')for z in json.load(open(f))}
H={(tuple(z['helpers']),tuple(z['profile'])):z for z in json.load(open('FMM-A1039-capacity-atlas-quotients-offset1.json'))}
def st(V,r):
    return sp.Matrix.hstack(*V)if V else sp.zeros(r,0)
def record(M):
    return [[str(x)for x in r]for r in M.tolist()]
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def prim(v):
    D=math.lcm(*(int(sp.denom(x))for x in v));z=[int(x*D)for x in v];g=math.gcd(*z)
    return tuple(x//(g if next(x for x in z if x)>0 else -g)for x in z)
def modmat(M):
    return np.array([[int(sp.numer(x))*pow(int(sp.denom(x)),-1,103)%103 for x in y]for y in M.tolist()],dtype=np.int64)
def run(e):
    m=e['profile'];h=e['helpers'];E=D0[tuple(h)];T=compact(I+h)
    L=[tuple(x)for x in E['lines']];S={z:i for i,z in enumerate(L)};n=len(L)
    W=sp.Matrix(L);dims=[len(k)for k in T[0]]
    X=[np.array(A,dtype=np.int64)for A in zip(*T)]
    A={j:[read(B[0]),sp.Matrix(L[j]),read(B[1])]for k,B in e['native_bases'].items()for j in [int(k)]}
    for i,B in enumerate(e['external_bases']):A[n+i]=list(map(read,B))
    id0=(tuple(h),tuple(m),tuple(e['visible_distribution']));E1=H[tuple(h),tuple(m)]
    Z=P.get(id0)if 'subchart'not in e else None
    if Z:
        if Z['proof']is not None:return dict(helpers=h,profile=m,visible_distribution=e['visible_distribution'],skipped='prior proof')
        A={int(j):list(map(read,x))for j,x in Z['final'].items()}
    in0={j:list(z)for j,z in A.items()}
    J=list(A);meta=[];proof=None;counts=collections.Counter()
    L0=[]
    for D in E['cuts']:
        d=dict(zip(D['J'],D['y']));L0.append(W.gauss_jordan_solve(sp.Matrix([d.get(j,0)for j in range(n)]))[0])
    PP=[st([L0[i]for i in J],dims[1]).T for r in (1,2)for J in itertools.combinations(range(len(L0)),r)]
    PP+=[read(z['projection'])for z in P1.get(id0,{}).get('tight',[])]
    C0=sorted({tuple(tuple(x)for x in w.tolist()):w for w in PP}.values(),key=lambda z:(sum(bool(any(z*T[1]))for T in A.values()),-z.rows))
    def projections(k,side):
        K0=[A[j][k]for j in J if j>=n]
        K0+=[read(E1['physical_uw_spaces'][side])]
        L1=[sp.eye(dims[k])]
        for d in (1,2,3):
            for J0 in itertools.combinations(K0,d):
                P=sp.Matrix.hstack(*J0);Q=st(P.T.nullspace(),P.rows).T
                if Q.rows and Q.rows<dims[k]:L1.append(Q)
        return list({tuple(tuple(x)for x in M.tolist()):M for M in L1}.values())
    U,V=projections(0,0),projections(2,1)
    L1=[]
    for P0,Q0 in itertools.product(U,V):
        K=[j for j,T in A.items()if any(P0*T[0])and any(Q0*T[2])]
        if all(j in K for j in J if j>=n):continue
        L1.append((len(K),-P0.rows*Q0.rows,K,P0,Q0))
    L1.sort(key=lambda t:(t[0],t[1]))
    for _,_,K,P0,Q0 in L1:
        if time.monotonic()>deadline:break
        Y0=(modmat(P0)@X[0].T)%103;Y2=(modmat(Q0)@X[2].T)%103
        counts['axis_projectors']+=1
        Y=[{j:T[1]for j,T in A.items()if j in K},{}]
        for T0 in C0:
            if time.monotonic()>deadline:break
            if T0.rows!=2:continue
            Y1=(modmat(T0)@X[1].T)%103
            S=[j for j in K if any(T0*A[j][1])]
            cap=sum(m[j]if j<n else 1 for j in S);c1=len(S)
            Z=np.einsum('ip,jp,kp->ijk',Y0,Y1,Y2,optimize=True)%103
            counts['middle_projections']+=1
            r0=[flint.nmod_mat(np.moveaxis(Z,j,0).reshape(Z.shape[j],-1).tolist(),103).rank()for j in range(3)]
            R=max(r0[0]-cap,r0[1]-c1,r0[2]-cap)
            if R>0:
                proof=dict(reason='split-projection-rank',projections=list(map(record,[P0,T0,Q0])),active=S,
                           ranks_lower=r0,capacities=[cap,c1,cap]);break
            Pencil0,Pencil1=Z[:,0,:],Z[:,1,:]
            v=r0[0]+r0[2]-cap-1
            if v<0:continue
            r=max(flint.nmod_mat(((Pencil0+i*Pencil1)%103).tolist(),103).rank()for i in (0,1,-1,2))
            if r>v:continue
            counts['Sylvester_candidates']+=1
            # A pencil's generic rank is at most v iff every degree<=v+1
            # minor vanishes. It is enough to evaluate v+2 exact samples.
            L0=P0*sp.Matrix(X[0].tolist()).T
            LL=T0*sp.Matrix(X[1].tolist()).T
            L2=Q0*sp.Matrix(X[2].tolist()).T
            Pencil0,Pencil1=[L0*sp.diag(*LL[j,:])*L2.T for j in range(2)]
            rv=[(Pencil0+i*Pencil1).rank()for i in range(v+2)]
            if max(rv)>v:continue
            proof=dict(reason='pencil-Sylvester',projections=list(map(record,[P0,T0,Q0])),active=S,
                       ranks_lower=[r0[0],r0[2]],rank_upper=v,capacities=[cap],samples=rv)
            break
            if r0[1]==c1 and c1>0:
                counts['middle-tight']+=1
        if proof:break
    print(h,m,e['visible_distribution'],dict(counts),proof is not None,flush=True)
    return dict(helpers=h,profile=m,visible_distribution=e['visible_distribution'],subchart=e.get('subchart'),counts=dict(counts),proof=proof)
out=[]
for e in [z for z in C if z['exclusion']is None and z['subchart'] in (0,1)][:a.limit]:
    if time.monotonic()>deadline:break
    out.append(run(e))
with Path(f'FMM-A1075-Sylvester-pencil-{a.tag}.json').open('x')as file:
    json.dump(out,file,separators=(',',':'));file.write('\n')
print('TOTAL',len(out),sum(x.get('proof')is not None for x in out),flush=True)
