from pathlib import Path
from fractions import Fraction as Q
from itertools import product
import sys,json,io
from contextlib import redirect_stdout
B=Path(__file__).resolve().parents[1]
sys.dont_write_bytecode=True
sys.path.insert(0,str(B/'f328-replay'))
with redirect_stdout(io.StringIO()):
 from check_graph_circuit_merge_and_spectator import connected,certify,solve,inv,rk,ei,zeros,tr,outer,sq,matvec
dot=lambda u,v:sum(x*y for x,y in zip(u,v))

def combine(spec,depth=0,name='r'):
    a,b,E,children=spec; local=connected(a,b,E)
    C=[combine(x,depth+1,name+str(j))for j,x in enumerate(children)]
    k=len(C);W=len(local)-1
    assert k<=W+1-a-b
    u0,v0=local[0]; U=tr([u for u,v in local[1:]]);Vt=tr([v for u,v in local[1:]])
    KL=solve(Vt)[1]; KR=solve(U)[1]
    aa=next(i for i,x in enumerate(u0)if x);bb=next(i for i,x in enumerate(v0)if x)
    c0=[u[aa]/u0[aa]for u,v in local[1:]];d0=[v[bb]/v0[bb]for u,v in local[1:]]
    RR=[]
    for z in KR:
        if len(RR)==k:break
        row=[dot(y,z)for y in KL]
        if rk([r[1]for r in RR]+[row])>len(RR):RR.append((z,row))
    assert len(RR)==k
    c=[];d=[]
    for j in range(k):
        x=solve([y for z,y in RR],ei(k,j))[0]
        c.append([c0[i]+sum(w[i]*z for w,z in zip(KL,x))for i in range(W)])
        d.append([d0[i]+RR[j][0][i]for i in range(W)])
    assert all(1+dot(c[i],d[j])==int(i==j)for i,j in product(range(k),repeat=2))
    uu=[a]+[len(z['rows'])for z in C];vv=[b]+[len(z['cols'])for z in C]
    aa0=[0]+[sum(uu[:j])for j in range(1,k+1)];bb0=[0]+[sum(vv[:j])for j in range(1,k+1)]
    T=[(u0+sum((z['T'][0][0]for z in C),[]),v0+sum((z['T'][0][1]for z in C),[]))]
    ls=[None]
    for i,(u,v) in enumerate(local[1:]):
        U0=u+sum(([c[j][i]*x for x in z['T'][0][0]]for j,z in enumerate(C)),[])
        V0=v+sum(([d[j][i]*x for x in z['T'][0][1]]for j,z in enumerate(C)),[])
        T.append((U0,V0));ls.append((name,i))
    slices=[]
    for i,j in E:
        localmat=outer(ei(a,i),ei(b,j))
        weights=solve(tr([outer(u,v)for u,v in local[1:]]),localmat)[0]
        slices.append((i,j,depth,[(name,k0,x)for k0,x in enumerate(weights)]))
    rows=[(name,depth)]*a;cols=[(name,depth)]*b
    for j,z in enumerate(C,1):
        for (u,v),label in zip(z['T'][1:],z['labels'][1:]):
            T.append((zeros(aa0[j])+u+zeros(sum(uu)-aa0[j]-len(u)),
                      zeros(bb0[j])+v+zeros(sum(vv)-bb0[j]-len(v))))
            ls.append(label)
        rows+=z['rows'];cols+=z['cols']
        slices.extend((i+aa0[j],q+bb0[j],e,p)for i,q,e,p in z['slices'])
    assert len(T)==len(slices)+1
    certify(T)
    dep=dict(rows+cols)
    for (u,v),n in zip(T[1:],ls[1:]):
        tt=n[0];dd=dep[tt]
        assert all(not x or d>dd or (core==tt and d==dd)for x,(core,d)in zip(u,rows))
        assert all(not x or d>dd or (core==tt and d==dd)for x,(core,d)in zip(v,cols))
    return dict(rows=rows,cols=cols,T=T,labels=ls,slices=slices)

def lift(X,s):
    U=tr([u for u,v in X['T']]);Vt=tr([v for u,v in X['T']]);V=tr(Vt)
    a=len(U);b=len(Vt);N=len(X['T']);a1=N-b
    for z in solve(Vt)[1]:
        if rk(U+[z])>len(U):U.append(z)
    assert len(U)==a1
    W=U+[solve(Vt,ei(b,j))[0]for j in range(b)]
    W0=inv(W);assert [z[a1:]for z in W0]==V
    H=max(x[1]for x in X['cols']+X['rows'])
    t=s**(2*H+1)
    scl=[s**d/t for _,d in X['rows']]+[s**(H+1)/t]*(a1-a)+[s**(-d)for _,d in X['cols']]
    ids=list(range(a))+list(range(a1,N));D=len(ids)
    F=[([scl[i]*W[i][j]for i in ids],[W0[j][i]/scl[i]for i in ids])for j in range(N)]
    C=[[Q(1)]*N];where={z:j for j,z in enumerate(X['labels'])}
    for _,_,d,co in X['slices']:
        c=zeros(N)
        for tag,i,x in co:c[where[(tag,i)]]=x*t/s**(2*d)
        C.append(c)
    M=[outer(u,v)for u,v in F]
    error=Q()
    for k,c in enumerate(C):
        norm=[sum(x*y for x,y in zip(c,z))for z in zip(*M)]
        if k==0:assert norm==outer_id(D);continue
        i,j,_,_=X['slices'][k-1]
        q=outer(ei(D,i),ei(D,a+j))
        error+=sum((x-y)**2 for x,y in zip(q,norm))
    amp=max(sq([c[j]for c in C])*sq(u)*sq(v)for j,(u,v)in enumerate(F))
    assert error<s*s*N**10 and amp*t*t<N**10
    return dict(vertices=D,count=N,H=H,s=str(s),coefficients=D*D*len(C),
                squared_error_over_s_squared=float(error/s**2),
                squared_amp_times_s_2_2H_plus_1=float(amp*t*t))

def outer_id(n):return [Q(int(i==j))for i,j in product(range(n),repeat=2)]
def complete(a,b,C=()): return a,b,list(product(range(a),range(b))),C
answer=[]
for S in [
  complete(2,3,(complete(2,1),complete(3,1))),
  complete(3,3,tuple(complete(2,1)for _ in range(4))),
  complete(2,2,(complete(2,2,(complete(1,1),)),)),
]:
    X=combine(S)
    for s in (Q(1,8),Q(1,64)):
        answer.append(lift(X,s))
print(json.dumps(dict(status='PASS',cases=answer,total_coefficients=sum(x['coefficients']for x in answer)),indent=2))
