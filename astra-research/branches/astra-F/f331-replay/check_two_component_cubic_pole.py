from pathlib import Path
from fractions import Fraction as Q
from itertools import product
import sys,json,io
from contextlib import redirect_stdout
sys.dont_write_bytecode=True
B=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(B/'f328-replay'))
with redirect_stdout(io.StringIO()):
 from check_graph_circuit_merge_and_spectator import connected,merge,solve,inv,rk,ei,zeros,tr,outer,sq

def build(a,b,E,c,d,F,s):
    A=connected(a,b,E);B=connected(c,d,F)
    p=len(E);q=len(F);N=p+q+1
    assert a+b+c+d<=N
    T,_=merge(A,B,Q(1))
    # R0 at merge parameter s=1. Scale U_B and V_B coordinates separately
    # to recover the exact circuit at s. First B-supported term is p+1.
    U=tr([u for u,v in T]);Vt=tr([v for u,v in T]);V=tr(Vt)
    a0=a+c;au=N-(b+d)
    for k in solve(Vt)[1]:
        if rk(U+[k])>len(U):U.append(k)
    W0=U+[solve(Vt,ei(b+d,j))[0]for j in range(b+d)]
    Wi=inv(W0)
    assert [r[au:]for r in Wi]==V
    assert all(not any(u[:a]) and not any(v[:b])for u,v in T[p+1:])
    coA=[solve(tr([outer(u,v)for u,v in A[1:]]),outer(ei(a,i),ei(b,j)))[0]for i,j in E]
    coB=[solve(tr([outer(u[c0:],v[b:])for u,v in T[p+1:] for c0 in (a,)]),outer(ei(c,i),ei(d,j)))[0]for i,j in F]
    # The full projection S(s) includes both component-dependent row scales
    # and the common upper/lower t^-1 gauge, with t=s^3.
    t=s**3; sc=[1/t]*a+[s/t]*c+[1/t]*(au-a0)+[Q(1)]*b+[1/s]*d
    mat=[( [sc[i]*W0[i][j]for i in range(N)], [Wi[j][k]/sc[k]for k in range(N)])for j in range(N)]
    C=[[Q(1)]*N]+[[Q(0)]+[t*x for x in z]+zeros(q)for z in coA]+[
       zeros(p+1)+[t*x/(s*s)for x in z]for z in coB]
    ids=list(range(a0))+list(range(au,N))
    assert len(ids)==a+b+c+d
    err=Q();count=0
    for row,co in enumerate(C):
        for i,j in product(ids,repeat=2):
            x=sum(f*u[i]*v[j]for f,(u,v)in zip(co,mat))
            if row==0:assert x==int(i==j);continue
            if row<=p:
                h,k=E[row-1]; target=int(i==h and j==au+k)
            else:
                h,k=F[row-1-p];target=int(i==a+h and j==au+b+k)
            err+=(x-target)**2;count+=1
    qamp=max(sq([C[k][j]for k in range(len(C))])*sq(u)*sq(v)for j,(u,v)in enumerate(mat))
    assert err>0 and err/s**2< N**10 and qamp*s**6<N**10
    return dict(count=N,physical=a+b+c+d,errors_replayed=count,t=str(s),
                norm_squared_error_over_s_squared=float(err/s**2),amplitude_squared_times_s_six=float(qamp*s**6))

res=[]
for a,b,c,d in ((2,2,1,1),(2,3,2,2),(3,3,2,2)):
    for j in (3,6):
        res.append(build(a,b,list(product(range(a),range(b))),c,d,list(product(range(c),range(d))),Q(1,2**j)))
print(json.dumps(dict(status='PASS',cases=res),indent=2))
