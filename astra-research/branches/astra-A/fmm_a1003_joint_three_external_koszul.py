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
    n=A.rows;J=np.array(list(itertools.combinations(range(n),3)),dtype=np.int64)
    t0,t1,t2=J.T
    N=list(map(integral,A.T.nullspace()))
    P=np.array([[x%101 for x in h]for h in N],dtype=np.int64).reshape((len(N),n))
    V=np.eye(n,dtype=np.int64)
    def row(f,g,h):
        return (f[t0]*(g[t1]*h[t2]-h[t1]*g[t2]) -
                f[t1]*(g[t0]*h[t2]-h[t0]*g[t2]) +
                f[t2]*(g[t0]*h[t1]-h[t0]*g[t1]))%101
    return [None,
            [row(f,g,h)for f,g,h in itertools.combinations(P,3)],
            [row(f,g,h)for (f,g),h in itertools.product(itertools.combinations(P,2),V)],
            [row(f,g,h)for f,(g,h) in itertools.product(P,itertools.combinations(V,2))]]
def wedge_check(arr,n):
    if not arr:return None
    d=n*(n-1)*(n-2)//6
    P=np.array(arr,dtype=np.int64)
    if len(P)<d:return None
    r=rkmod(P)
    if r==d:return 'full_mod101',d,0
    return None
def run(E):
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
    N={side:[A[i][side].T.nullspace()for i in range(len(D))]for side in range(2)}
    Y=[z3.Int('m'+str(i))for i in range(n)];G=[z3.Sum(*[Y[j]for j in z['J']])for z in D]
    YS=z3.Solver();YS.add(z3.Sum(*Y)==15,*[x>=0 for x in Y])
    for g,z in zip(G,D):YS.add(g>=z['rank']-3)
    J0=json.load(open(f'FMM-A1002-projection-koszul-cuts-e3-offset0.json'))
    for E0 in J0:
        if E0['helpers']!=E['helpers']:continue
        for z in E0['cuts']:
            if z['rank']>3:YS.add(z3.Sum(*[Y[k]for k in z['sup']])>=z['rank']-3)
    def exclude(m):
        cap=[sum(m[i]for i in z['J'])for z in D]
        d=[z['rank']-c for z,c in zip(D,cap)]
        pos=sorted([i for i,e in enumerate(d)if e>0],key=lambda i:(-d[i],D[i]['rank']))
        assert all(e<=3 for e in d)
        tight=[i for i in pos if d[i]==3]
        for side in range(2):
            ambient=A[0][side].rows;C={}
            for i in tight:
                for j in (*D[i]['J'],n):
                    if j<n and not m[j]:continue
                    B=A[i][side];W,J=C.get(j,(None,[]));W=B if W is None else meet(W,B)
                    JJ=J+[i];b=(3 if j==n else m[j]);C[j]=(W,JJ)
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
                        q=sum(3 if j==n else m[j]for j in J);delta=z['rank']-(cap[i]+3-q)
                        if delta<=0:continue
                        W=sp.Matrix.hstack(*[C[j][0]for j in J]);U=sp.Matrix.hstack(*W.columnspace())
                        e=defsum(U,A[i][side])
                        if e<delta:
                            return dict(reason='native-projection',test=i,groups=J,side=side,need=delta,actual=e,
                                        saturated=[C[j][1]for j in J]),None
            # Restrict the third exterior power to the common fully
            # saturated space before writing any Pluecker rows.
            if n not in C:continue
            R0,K0=C[n];ambient=R0.cols
            if ambient<3:continue
            rows=[];K=list(K0)
            for i in pos:
                if i in K0:continue
                V0=sp.Matrix.hstack(*N[side][i]).T*R0 if N[side][i]else sp.zeros(0,ambient)
                R1=V0.nullspace()
                if len(R1)<d[i]:
                    J=K+[i]
                    return dict(reason='projected-grassmann-dimension',side=side,cuts=J,deficits=[d[t]for t in J],
                                dim_before=ambient,dim_meet=len(R1)),(J,[d[t]for t in J])
                if len(R1)==ambient:continue
                MV=sp.Matrix.hstack(*R1)if R1 else sp.zeros(ambient,0)
                data=occdata(MV)[d[i]];rows.extend(data);K.append(i)
                R=wedge_check(rows,ambient)
                if R is not None:
                    return dict(reason='projected-grassmann',side=side,cuts=K,deficits=[d[i]for i in K],rank_note=R),(K,[d[i]for i in K])
        return None,None
    out=[];unknown=[];n0=0;status='deadline';seeds=[]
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
            if len(unknown)>=12:break
        if clause is not None:
            J,b=clause;YS.add(z3.Or(*[G[i]>=D[i]['rank']-d+1 for i,d in zip(J,b)]))
        elif proof is not None and proof['reason']=='native-dimension':
            K=proof['saturated']
            V=[G[i]>=D[i]['rank']-2 for i in K]
            if proof['group']<n:V.append(Y[proof['group']]<=proof['dimension'])
            else:assert proof['dimension']<3
            YS.add(z3.Or(*V))
        elif proof is not None and proof['reason']=='native-projection':
            K=set(itertools.chain(*proof['saturated']));J=proof['groups'];i=proof['test']
            V=[G[j]>=D[j]['rank']-2 for j in K]
            W=G[i]+(0 if n in J else 3)-z3.Sum(*[Y[j]for j in J if j<n])
            V.append(W>=D[i]['rank']-proof['actual'])
            YS.add(z3.Or(*V))
        else:YS.add(z3.Or(*[y!=i for y,i in zip(Y,m)]))
    C=dict(collections.Counter(z['reason']for z in out))
    print(E['helpers'],status,n0,C,'unknown',len(unknown),flush=True)
    return dict(helpers=E['helpers'],axis=ax,status=status,total=n0,excluded=out,unknown=unknown,counts=C)
E=json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))
out=[]
for q in E:
    if time.monotonic()>deadline:break
    if q['helpers'] in R:out.append(run(q))
with Path(f'FMM-A1003-joint-three-external-koszul-offset{a.offset}.json').open('x')as file:
    json.dump(out,file,separators=(',',':'));file.write('\n')
print('TOTAL',len(out),'rigorously closed',sum(z['status']=='unsat'and not z['unknown']for z in out),flush=True)
