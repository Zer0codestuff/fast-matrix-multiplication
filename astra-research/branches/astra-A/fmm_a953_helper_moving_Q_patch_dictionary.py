"""Combine integer and rational local replacements in a common full tensor dictionary."""
import argparse,collections,glob,itertools,json,math,time
from pathlib import Path
from fractions import Fraction as Q
import z3
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--rational',type=int,default=4);a=p.parse_args()
t0=time.monotonic();O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
def norm(v):
    v=[Q(x)for x in v];h=math.lcm(*(x.denominator for x in v))
    Y=tuple(int(x*h)for x in v);g=math.gcd(*Y)
    if not g:return Y,Q(0)
    if next(x for x in Y if x)<0:g=-g
    return tuple(x//g for x in Y),Q(g,h)
def assoc(Z):
    A=collections.Counter()
    for t in Z:
        X,c=zip(*(norm(v)for v in t));A[X]+=math.prod(c)
    return {i:x for i,x in A.items()if x}
def expand(T):
    D=collections.Counter()
    for Z,t in T.items():
        X=[[(i,x)for i,x in enumerate(v)if x]for v in Z]
        for (i,u),(j,v),(k,w) in itertools.product(*X):D[i,j,k]+=t*u*v*w
    return {i:x for i,x in D.items()if x}
base0=list(zip(*(O[k]for k in 'uvw')));base=assoc(base0)
truth={(7*i+k,9*k+j,7*j+i):1 for i,k,j in itertools.product(range(7),range(7),range(9))}
assert expand(base)==truth and len(base)==313
F=[]
for f in sorted(glob.glob('FMM-A951-exact-Q313-helper-tangent-seed*.json')+glob.glob('FMM-A946-exact-Z313-packet*-seed*.json')):
    W=json.load(open(f));X=assoc(zip(*(W[k]for k in 'uvw')))
    F.append((f,X))
if a.rational:
    for k,r in enumerate(json.load(open('FMM-A945-rational-packet-archive-offset0.json'))):
        loc=set(r['slots'])
        keep=[x for i,x in enumerate(base0)if i not in loc]
        A=[[[Q(x)for x in v]for v in M]for M in r['maps']]
        def lift(T):
            V=[]
            for t in T:
                w=[tuple(sum(m[j]*Q(t[k][j])for j in range(len(m)))for m in W)for k,W in enumerate(A)]
                w[2]=tuple(Q(t[3])*x for x in w[2]);V.append(w)
            return assoc(keep+V)
        for j,t in enumerate(r['verified'][:a.rational]):
            F.append((f'A945-packet{k}-variant{j}',lift(t)))
roles={}
active=set()
for f,Y in F:
    L=set(base)|set(Y);D={x:Y.get(x,0)-base.get(x,0)for x in L if Y.get(x,0)!=base.get(x,0)}
    assert not expand(D),(f,len(D))
    active.update(D);roles[f]=D
fixed=set(base)-active
D=sorted(active,key=lambda q:(q not in base,q));I={t:j for j,t in enumerate(D)}
B=[];ker=[];E={};T=[]
for t in D:
    X=[[(i,x)for i,x in enumerate(v)if x]for v in t]
    T.append({(i,j,k):u*v*w for (i,u),(j,v),(k,w) in itertools.product(*X)})
def erase(A,B,c):
    for i,x in B.items():
        z=A.get(i,0)-c*x
        if z:A[i]=z
        else:A.pop(i,None)
for j,r in enumerate(T):
    x={k:Q(v)for k,v in r.items()};a0={j:Q(1)}
    while x:
        k=min(x);c=x[k]
        if k not in E:
            E[k]=({i:y/c for i,y in x.items()},{i:y/c for i,y in a0.items()});break
        V,W=E[k];erase(x,V,c);erase(a0,W,c)
    if not x:
        Y=collections.Counter()
        for i,c in a0.items():
            for j0,x0 in T[i].items():Y[j0]+=c*x0
        assert not any(Y.values())
        ker.append(a0)
par=list(range(len(D)))
def root(i):
    while par[i]!=i:par[i]=par[par[i]];i=par[i]
    return i
for W in ker:
    J=list(W);h=root(J[0])
    for i in J[1:]:par[root(i)]=h
K=collections.defaultdict(list);N=collections.defaultdict(list)
for i in range(len(D)):N[root(i)].append(i)
for W in ker:K[root(next(iter(W)))].append(W)
def rational(x):return z3.Q(x.numerator,x.denominator)
print('sources',len(F),'active rational atoms',len(D),'fixed',len(fixed),'kernel',len(ker),'components',len(N),flush=True)
reports=[];win=None
for h,J in sorted(N.items(),key=lambda x:len(x[1])):
    W=K[h];count=sum(D[i]in base for i in J)
    if not W or not count:continue
    solver=z3.SolverFor('QF_LRA');solver.set(timeout=max(100,int(1000*min(8,t0+a.seconds-time.monotonic()))))
    Q0=[z3.Real('q'+str(i))for i in range(len(W))];parts=collections.defaultdict(list)
    for z,b in zip(Q0,W):
        for j,c in b.items():parts[j].append(z*rational(c))
    A=[rational(Q(base.get(D[j],0)))+z3.Sum(*parts[j])for j in J]
    solver.add(z3.PbLe([(v!=0,1)for v in A],count-1));M=solver.check()
    reports.append(dict(atoms=len(J),nullity=len(W),baseline=count,result=str(M)))
    print('component',len(J),len(W),count,M,flush=True)
    if M==z3.sat:
        m=solver.model();R0=dict(base)
        for j,v in zip(J,A):
            x=m.eval(v,model_completion=True);q=Q(x.numerator_as_long(),x.denominator_as_long())
            if q:R0[D[j]]=q
            else:R0.pop(D[j],None)
        assert len(R0)<=312 and expand(R0)==truth
        win=f'FMM-A953-exact-Q-779-rank{len(R0)}.json'
        U=[(k[0],k[1],tuple(c*x for x in k[2]))for k,c in R0.items()]
        with Path(win).open('x')as file:
            json.dump(dict(n=O['n'],m=len(U),**{s:[[str(x)for x in v]for v in V]for s,V in zip('uvw',zip(*U))}),file,separators=(',',':'));file.write('\n')
        print('VERIFIED',win,flush=True);break
with Path(f'FMM-A953-exact-Q313-patch-dictionary-rational{a.rational}.json').open('x')as file:
    json.dump(dict(sources=[f for f,X in F],active=len(D),kernel=len(ker),components=reports,witness=win),
              file,indent=2);file.write('\n')
