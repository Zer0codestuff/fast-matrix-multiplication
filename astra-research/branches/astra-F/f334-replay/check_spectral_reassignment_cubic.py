from pathlib import Path
from fractions import Fraction as Q
from itertools import product
import sys,json,io
from contextlib import redirect_stdout
B=Path(__file__).resolve().parents[1]
sys.dont_write_bytecode=True
sys.path.insert(0,str(B/'f328-replay'))
with redirect_stdout(io.StringIO()):
 from check_graph_circuit_merge_and_spectator import connected,solve,inv,rk,ei,zeros,tr,outer,sq

def plus(a,b):return [x+y for x,y in zip(a,b)]
def flatten(E,a,b):return [int((i,j)in E)for i,j in product(range(a),range(b))]

def donor(a,b,E,upper,s):
    T=connected(a,b,E);R=len(T)
    U=tr([u for u,v in T]); Vt=tr([v for u,v in T])
    extra=R-a-b
    assert extra>0
    if upper:
        for x in solve(Vt)[1]:
            if rk(U+[x])>len(U):U.append(x)
        assert len(U)==a+extra
        a1=a+extra;b1=b; spec=a
    else:
        for x in solve(U)[1]:
            if rk(Vt+[x])>len(Vt):Vt.append(x)
        assert len(Vt)==b+extra
        a1=a;b1=b+extra;spec=a+b
    V=tr(Vt)
    W=U+[solve(Vt,ei(b1,j))[0]for j in range(b1)]
    Wi=inv(W)
    assert [r[a1:]for r in Wi]==V
    tau=s**3
    scale=[1/tau]*a+[s*s/tau]*(a1-a)+[Q(1)]*b+[1/(s*s)]*(b1-b)
    slots=list(range(a))+list(range(a1,a1+b))+[spec]
    assert len(set(slots))==a+b+1
    F=[([scale[x]*W[x][j]for x in slots],[Wi[j][x]/scale[x]for x in slots])for j in range(R)]
    mats=tr([outer(u,v)for u,v in T])
    C=[[Q(1)]*R]+[[tau*z for z in solve(mats,outer(ei(a,i),ei(b,j)))[0]]for i,j in E]
    return F,C

def tree_reassignment(graphs,r0,c0,E0,s):
    rB=r0+c0; assert len(graphs)<=rB
    U=[];V=[];d_profiles=[]
    for i in range(rB):
        x=ei(rB,i);y=ei(rB,i)
        for a,b0 in E0:
            b=r0+b0
            if b==i:x[a]+=1/s
            if a==i:y[b]-=1/s
        U.append(x);V.append(y)
    for a,b0 in E0:
        b=r0+b0; W={b}
        while True:
            new=W|{i for i,j in E0 if (i,j)!=(a,b0) and r0+j in W}|{r0+j for i,j in E0 if (i,j)!=(a,b0)and i in W}
            if new==W:break
            W=new
        dd=[int(i in W)for i in range(rB)]
        assert [dd[r0+j]-dd[i]for i,j in E0]==[int((i,j)==(a,b0))for i,j in E0]
        d_profiles.append(dd)
    dims=[a+b for a,b,E in graphs]; DA=sum(dims);D=DA+rB;pA=sum(len(e)for a,b,e in graphs);p=pA+len(E0)
    T=[];target=[ [Q(int(i==j))for i,j in product(range(D),repeat=2)] ]; offset=0;ecount=0
    for i,(a,b,E) in enumerate(graphs):
        F,C=donor(a,b,E,upper=(i>=r0),s=s)
        n=a+b
        assert (sq(U[i])>1)==(i>=r0) and (sq(V[i])>1)==(i<r0)
        for j,(u,v) in enumerate(F):
            o=zeros(offset)+u[:n]+zeros(DA-offset-n)+[u[-1]*x for x in U[i]]
            z=zeros(offset)+v[:n]+zeros(DA-offset-n)+[v[-1]*x for x in V[i]]
            coef=[Q(1)]+zeros(ecount)+[x[j]for x in C[1:]]+zeros(pA-ecount-len(E))+[s*d[i]for d in d_profiles]
            T.append((coef,o,z))
        for a0,b0 in E:target.append(outer(ei(D,offset+a0),ei(D,offset+a+b0)))
        ecount+=len(E);offset+=n
    for i in range(len(graphs),rB):
        T.append(([Q(1)]+zeros(pA)+[s*d[i]for d in d_profiles],zeros(DA)+U[i],zeros(DA)+V[i]))
    target.extend(outer(ei(D,DA+a),ei(D,DA+r0+b))for a,b in E0)
    assert len(T)==p+1
    c_sq=0
    for k,W in enumerate(target):
        for ij,z in enumerate(W):
            i,j=divmod(ij,D);v=sum(q[k]*o[i]*w[j] for q,o,w in T)
            err=v-z
            if k==0:assert not err
            c_sq+=err*err
    amp2=max(sq(q)*sq(o)*sq(w)for q,o,w in T)
    assert c_sq>0 and c_sq/s**2<D**6 and amp2*s**6<D**8
    return dict(D=D,R=len(T),donors=len(graphs),t=str(s),coefficients=(p+1)*D*D,
                epsilon_squared_over_s_squared=float(c_sq/s**2),
                amplitude_squared_times_s_six=float(amp2*s**6))

res=[]
def cycle(h):return h,h,[(i,i)for i in range(h)]+[(i,(i+1)%h)for i in range(h)]
for donor_groups,a,b,E in (
    ([cycle(2),cycle(2)],1,1,[(0,0)]),
    ([cycle(2),cycle(3),cycle(2)],1,2,[(0,0),(0,1)]),
    ([cycle(2)]*4,2,2,[(0,0),(0,1),(1,1)]),
    ([cycle(2)]*2,2,3,[(0,0),(0,1),(1,1),(1,2)]),
    ([(2,3,list(product(range(2),range(3))))]*2,1,1,[(0,0)]),
  ):
    for k in (3,6):res.append(tree_reassignment(donor_groups,a,b,E,Q(1,2**k)))
print(json.dumps(dict(status='PASS',cases=res,total_coefficients=sum(x['coefficients']for x in res)),indent=2))
