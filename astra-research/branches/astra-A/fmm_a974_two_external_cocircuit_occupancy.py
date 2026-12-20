"""Finite conditional 2-space obstruction in native fixed-line matrix slices."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import flint,sympy as sp,z3
p=argparse.ArgumentParser();p.add_argument('--axes',default='1');p.add_argument('--offset',type=int,default=0)
p.add_argument('--limit',type=int,default=8);p.add_argument('--seconds',type=int,default=105)
p.add_argument('--models',type=int,default=400);a=p.parse_args();deadline=time.monotonic()+a.seconds
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
def rk(X):return flint.fmpq_mat([[str(z)for z in r]for r in X.tolist()]).rref()[1]
def meet(A,B):
    if not A.cols or not B.cols:return sp.zeros(A.rows,0)
    T=A.row_join(-B).nullspace()
    return A*sp.Matrix.hstack(*T)[:A.cols,:] if T else sp.zeros(A.rows,0)
def defsum(A,B):return A.cols+B.cols-rk(A.row_join(B))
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
    Y=[z3.Int('m'+str(i))for i in range(n)]
    G=[z3.Sum(*[Y[j]for j in z['J']])for z in D]
    YS=z3.Solver();YS.add(z3.Sum(*Y)<=16,*[x>=0 for x in Y])
    for g,z in zip(G,D):YS.add(g>=z['rank']-2)
    shortcuts={};traces=[];unknown=[];count=collections.Counter()
    def exact_pair(i,j,axis):
        k=(*sorted((i,j)),axis)
        if k not in shortcuts:shortcuts[k]=defsum(A[i][axis],A[j][axis])
        return shortcuts[k]
    def exclude(m):
        d=[z['rank']-sum(m[i]for i in z['J'])for z in D]
        pos=sorted([i for i,e in enumerate(d)if e>0],key=lambda i:(-d[i],D[i]['rank']))
        assert all(e<=2 for e in d)
        tight=[i for i in pos if d[i]==2]
        for side in range(2):
            if tight:
                C=A[tight[0]][side];J=tight[:1]
                for i in tight[1:]:
                    C=meet(C,A[i][side]);J.append(i)
                    if C.cols<2:return 'tight',side,J,[d[i]for i in J]
                for i in pos[len(tight):]:
                    if defsum(C,A[i][side])<d[i]:
                        K=J+[i];return 'tight-plus',side,K,[d[j]for j in K]
            choices=[(i,j)for i,j in itertools.combinations(pos,2)
                     if A[i][side].cols+A[j][side].cols<=A[i][side].rows]
            for i,j in choices:
                if exact_pair(i,j,side):continue
                if d[i]+d[j]>2:return 'disjoint-two',side,[i,j],[d[i],d[j]]
                A0,B0=A[i][side],A[j][side];P=A0.row_join(B0)
                U=sp.eye(A0.cols);V=sp.eye(B0.cols);J=[i,j]
                for k in pos:
                    if k in (i,j)or exact_pair(i,k,side)or exact_pair(j,k,side):continue
                    Z=P.row_join(-A[k][side]).nullspace()
                    J.append(k)
                    if not Z:return 'disjoint-three',side,[i,j,k],[d[i],d[j],d[k]]
                    W=sp.Matrix.hstack(*Z)
                    W0=W[:A0.cols,:];W1=W[A0.cols:P.cols,:]
                    B=sp.Matrix.hstack(*W0.columnspace());C=sp.Matrix.hstack(*W1.columnspace())
                    U=meet(U,B);V=meet(V,C)
                    if not U.cols or not V.cols:return 'transversal',side,J,[d[h]for h in J]
        return None
    status='deadline';total=0
    for _ in range(a.models):
        if time.monotonic()>deadline:break
        YS.set(timeout=max(50,int(1000*min(3,deadline-time.monotonic()))))
        stat=YS.check();status=str(stat)
        if stat!=z3.sat:break
        m=[YS.model().eval(y).as_long()for y in Y];total+=1
        e=exclude(m)
        if e is None:
            unknown.append(m);YS.add(z3.Or(*[y!=i for y,i in zip(Y,m)]))
            if len(unknown)>=30:break
        else:
            k,side,J,b=e
            YS.add(z3.Or(*[G[i]>=D[i]['rank']-d+1 for i,d in zip(J,b)]))
            traces.append(dict(model=m,reason=k,side=side,cuts=J,deficits=b));count[k]+=1
    print(E['helpers'],ax,status,total,dict(count),'unknown',len(unknown),flush=True)
    return dict(helpers=E['helpers'],axis=ax,status=status,total=total,traces=traces,unknown=unknown,counts=dict(count))
E=[q for fn in ('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json','FMM-A971-cocircuit-native-line-hybrids-e0-axis02-offset0.json')
   for q in json.load(open(fn))if str(q['axis'])in a.axes and q['helpers']in R]
out=[]
for q in E:
    if time.monotonic()>deadline:break
    out.append(run(q))
with Path(f'FMM-A974-two-external-occupancy-axis{a.axes}-offset{a.offset}.json').open('x')as file:
    json.dump(out,file,separators=(',',':'));file.write('\n')
print('TOTAL',len(out),'rigorously closed',sum(z['status']=='unsat'and not z['unknown']for z in out),flush=True)
