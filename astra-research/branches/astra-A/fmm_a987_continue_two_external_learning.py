"""One common exceptional plane + the native directions in saturated slices."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint,sympy as sp,z3
p=argparse.ArgumentParser();p.add_argument('--offset',type=int,default=0);p.add_argument('--limit',type=int,default=8)
p.add_argument('--seconds',type=int,default=95);p.add_argument('--models',type=int,default=80)
a=p.parse_args();deadline=time.monotonic()+a.seconds
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
s=Path('fmm_a974_two_external_cocircuit_occupancy.py').read_text();exec(s[s.index('def rk('):s.index('def run(')])
def rkmod(P,p=101):
    return flint.nmod_mat((P%p).tolist(),p).rank()
def integral(H):
    return [int(x)for x in H*math.lcm(*(int(sp.denom(x))for x in H))]
def occdata(A):
    n=A.rows;J=list(itertools.combinations(range(n),2));P=A.T.nullspace()
    I=list(map(integral,P));V=[]
    for f in I:
        for i in range(n):
            V.append([f[j]*int(k==i)-f[k]*int(j==i)for j,k in J])
    W=[]
    for f,g in itertools.combinations(I,2):
        W.append([f[j]*g[k]-f[k]*g[j]for j,k in J])
    return [None,W,V]
def wedge_check(arr,n):
    if not arr:return None
    d=n*(n-1)//2
    P=np.array([[x%101 for x in r]for r in arr],dtype=np.int64)
    r=rkmod(P)
    if r==d:return 'full_mod101',d,0
    if r<d-8:return None
    K=flint.fmpz_mat(arr);X,q=K.nullspace()
    if not q:return 'full_Q',d,0
    if q>5:return None
    J=list(itertools.combinations(range(n),2));K={z:i for i,z in enumerate(J)}
    I=list(itertools.combinations_with_replacement(range(q),2));B=[]
    for i,j,k,l in itertools.combinations(range(n),4):
        rows=[(K[i,j],K[k,l],1),(K[i,k],K[j,l],-1),(K[i,l],K[j,k],1)]
        V=[]
        for a,b in I:
            V.append(sum(s*(int(X[u,a])*int(X[v,b])+(int(X[u,b])*int(X[v,a])if a!=b else 0))for u,v,s in rows))
        if any(V):B.append(V)
    if B and rkmod(np.array([[t%101 for t in V]for V in B],dtype=np.int64))==len(I):return 'quadric_monomial_span',r,q
    return None
def run(E,H):
    ax=E['axis'];u,v=[k for k in range(3)if k!=ax];T=compact(I+E['helpers'])
    L=[tuple(x)for x in E['lines']];S={z:i for i,z in enumerate(L)};n=len(L)
    Z=[sp.zeros(len(T[0][u]),len(T[0][v]))for j in L]
    for t in T:
        v0=list(t[ax]);f=math.gcd(*v0)*(1 if next(x for x in v0 if x)>0 else -1)
        Z[S[tuple(x//f for x in v0)]]+=f*sp.Matrix(t[u])*sp.Matrix(t[v]).T
    D=E['cuts'];A={}
    for i,z in enumerate(D):
        M=sum((c*Z[j]for c,j in zip(z['y'],z['J'])),sp.zeros(*Z[0].shape))
        assert rk(M)==z['rank']
        A[i]=[sp.Matrix.hstack(*P.columnspace())for P in (M,M.T)]
    P={side:[occdata(A[i][side])for i in range(len(D))]for side in range(2)}
    Y=[z3.Int('m'+str(i))for i in range(n)];G=[z3.Sum(*[Y[j]for j in z['J']])for z in D]
    YS=z3.Solver();YS.add(z3.Sum(*Y)<=16,*[x>=0 for x in Y])
    for g,z in zip(G,D):YS.add(g>=z['rank']-2)
    for h in H['traces']:
        YS.add(z3.Or(*[G[i]>=D[i]['rank']-d+1 for i,d in zip(h['cuts'],h['deficits'])]))
    def exclude(m):
        cap=[sum(m[i]for i in z['J'])for z in D]
        d=[z['rank']-c for z,c in zip(D,cap)]
        pos=sorted([i for i,e in enumerate(d)if e>0],key=lambda i:(-d[i],D[i]['rank']))
        assert all(e<=2 for e in d)
        tight=[i for i in pos if d[i]==2]
        for side in range(2):
            ambient=A[0][side].rows;C={}
            for i in tight:
                for j in (*D[i]['J'],n):
                    if j<n and not m[j]:continue
                    B=A[i][side];W,J=C.get(j,(None,[]));W=B if W is None else meet(W,B)
                    JJ=J+[i];b=(2 if j==n else m[j]);C[j]=(W,JJ)
                    if W.cols<b:
                        return dict(reason='native-dimension',group=j,side=side,saturated=JJ,dimension=W.cols),None
            if C:
                for i,z in enumerate(D):
                    slots=[j for j in (*z['J'],n)if j in C and (j==n or m[j])]
                    # Dropping directions known from tight slices cannot remove
                    # too few dimensions from the actual contraction.
                    group=[(j,)for j in slots]+list(itertools.combinations(slots,2))
                    if len(slots)>2:group.append(tuple(slots))
                    for J in group:
                        q=sum(2 if j==n else m[j]for j in J);delta=z['rank']-(cap[i]+2-q)
                        if delta<=0:continue
                        W=sp.Matrix.hstack(*[C[j][0]for j in J]);U=sp.Matrix.hstack(*W.columnspace())
                        e=defsum(U,A[i][side])
                        if e<delta:
                            return dict(reason='native-projection',test=i,groups=J,side=side,need=delta,actual=e,
                                        saturated=[C[j][1]for j in J]),None
            W=[];K=[]
            for i in pos:
                W.extend(P[side][i][d[i]]);K.append(i)
                R=wedge_check(W,ambient)
                if R is not None:
                    return dict(reason='plucker',side=side,cuts=K,deficits=[d[i]for i in K],rank_note=R),(K,[d[i]for i in K])
        return None,None
    out=[];unknown=[];n0=0;status='deadline';seeds=list(H['unknown'])
    try:extra=json.load(open(f'FMM-A980-pencil-face-oracle-offset{a.offset}.json'))
    except FileNotFoundError:extra=[]
    for z in extra:
        if z['helpers']!=E['helpers'] or not z['excluded']:continue
        YS.add(z3.Or(*[y!=i for y,i in zip(Y,z['profile'])]))
    # Seed tests may have already been excluded by a trusted pencil-face proof.
    seeds=[m for m in seeds if not any(z['excluded'] and z['helpers']==E['helpers'] and z['profile']==m for z in extra)]
    def learn(proof,clause,m):
        if clause is not None:
            J,b=clause;YS.add(z3.Or(*[G[i]>=D[i]['rank']-d+1 for i,d in zip(J,b)]))
        elif proof is not None and proof['reason']=='native-dimension':
            K=proof['saturated']
            V=[G[i]>=D[i]['rank']-1 for i in K]
            if proof['group']<n:V.append(Y[proof['group']]<=proof['dimension'])
            else:assert proof['dimension']<2
            YS.add(z3.Or(*V))
        elif proof is not None and proof['reason']=='native-projection':
            K=set(itertools.chain(*proof['saturated']));J=proof['groups'];i=proof['test']
            V=[G[j]>=D[j]['rank']-1 for j in K]
            W=G[i]+(0 if n in J else 2)-z3.Sum(*[Y[j]for j in J if j<n])
            V.append(W>=D[i]['rank']-proof['actual'])
            YS.add(z3.Or(*V))
        elif m is not None:YS.add(z3.Or(*[y!=i for y,i in zip(Y,m)]))
    old=json.load(open('FMM-A981-strong-learning-plucker-native-propagation-offset0.json'))
    for E0 in old:
        if E0['helpers']!=E['helpers']:continue
        for row in E0['excluded']:
            clause=(row['cuts'],row['deficits']) if row['reason']=='plucker' else None
            learn(row,clause,None)
    for name in ('A981-residue','A983-full'):
        path=Path(f'FMM-A982-independent-two-external-pencil-face-verification-{name}.json')
        if not path.exists():continue
        for z in json.load(open(path)):
            if z['verified'] and z['helpers']==E['helpers']:
                YS.add(z3.Or(*[y!=i for y,i in zip(Y,z['profile'])]))
    seeds=[]
    for k in range(a.models):
        if time.monotonic()>deadline:break
        if seeds:m=seeds.pop(0)
        else:
            YS.set(timeout=max(50,int(1000*min(3,deadline-time.monotonic()))))
            stat=YS.check();status=str(stat)
            if stat!=z3.sat:break
            m=[YS.model().eval(y).as_long()for y in Y]
        proof,clause=exclude(m);n0+=1
        if proof is not None:out.append(dict(profile=m,**proof))
        else:
            unknown.append(m)
            if len(unknown)>=22:break
        learn(proof,clause,m)
    C=dict(collections.Counter(z['reason']for z in out))
    print(E['helpers'],status,n0,C,'unknown',len(unknown),flush=True)
    return dict(helpers=E['helpers'],axis=ax,status=status,total=n0,excluded=out,unknown=unknown,counts=C)
E=json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))
H=json.load(open('FMM-A974-two-external-occupancy-axis1-offset0.json'))
H={tuple(z['helpers']):z for z in H}
out=[]
for q in E:
    if time.monotonic()>deadline:break
    j=tuple(q['helpers'])
    if q['helpers'] in R:out.append(run(q,H[j]))
with Path(f'FMM-A987-continuing-two-external-learning-offset{a.offset}.json').open('x')as file:
    json.dump(out,file,separators=(',',':'));file.write('\n')
print('TOTAL',len(out),'rigorously closed',sum(z['status']=='unsat'and not z['unknown']for z in out),flush=True)
