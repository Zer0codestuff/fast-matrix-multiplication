from pathlib import Path
from itertools import product
from math import comb
import sys,json
sys.dont_write_bytecode=True
branch=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(branch/'f340-replay'))
from exact_pencil_utils import *

def degset(q,d):
    S=[x for x in product(range(d+1),repeat=q)if sum(x)<=d]
    return sorted(S,key=lambda x:(sum(x),x))

def diag_move(x,j,k):
    y=list(x);y[j]+=k;return tuple(y)

def mul_linear(P,j,c):
    out={}
    for x,a in P.items():
        y=diag_move(x,j,1)
        out[y]=out.get(y,Q(0))+a
        out[x]=out.get(x,Q(0))+c*a
    return {x:a for x,a in out.items()if a}

def p_add(P,Q0,c):
    o=P.copy()
    for x,a in Q0.items():o[x]=o.get(x,Q(0))+c*a
    return {x:a for x,a in o.items()if a}

def p_val(P,x):
    val=Q(0)
    for k,c in P.items():
        y=c
        for z,a in zip(x,k):y*=z**a
        val+=y
    return val

def p_diff(P,j):return {diag_move(x,j,-1):a*x[j]for x,a in P.items()if x[j]}

def direct_eval(q,d,t):
    S=degset(q,d);n=len(S);idx={x:i for i,x in enumerate(S)}
    assert n==comb(d+q,q)
    def val(a,b):
        x=Q(1)
        for i,k in zip(a,b):
            for j in range(k):x*=t*(i-j)
        return x
    W=[[val(a,b)for b in S]for a in S]
    Wi=inv(W)
    assert mm(W,Wi)==eye(n)
    amp2=Q(0)
    for i,a in enumerate(S):
        amp2=max(amp2,sq(W[i])*sq([z[i]for z in Wi])*(1+sum((t*z)**2 for z in a)))
    assert amp2*t**(2*d)<(n+1)**(4*d)
    Ws=[]
    for j in range(q):
        target=Z(n,n)
        for k,b in enumerate(S):
            y=diag_move(b,j,1)
            if y in idx:target[idx[y]][k]=Q(1)
        nodes=[t*a[j]for a in S];actual=mm(mm(Wi,diag(nodes)),W)
        assert actual==add(target,diag(nodes))
        Ws.append(actual)
    assert all(mm(A,B)==mm(B,A) for A in Ws for B in Ws)
    return dict(q=q,d=d,count=n,scale=str(t),coefficients=(q+1)*n*n,amplitude2_scale=float(amp2*t**(2*d)))

def symbolic_grid(q,d,t):
    nodes=degset(q,d);boundary=[b for b in degset(q,d+1)if sum(b)==d+1]
    Ps={}
    for b in boundary:
        P={(0,)*q:Q(1)}
        for j,k in enumerate(b):
            for i in range(k):P=mul_linear(P,j,-t*i)
        assert P[b]==1
        assert all((sum(x)<=d or x==b)for x in P)
        assert not any(p_val(P,[t*y for y in z])for z in nodes)
        Ps[b]=P
    syz=[]
    for a,P in Ps.items():
        for i,j in product(range(q),repeat=2):
            if i==j or not a[i]:continue
            b=diag_move(diag_move(a,i,-1),j,1)
            lhs=p_add(mul_linear(P,j,0),mul_linear(Ps[b],i,0),-1)
            cs={c:y for c,y in lhs.items()if sum(c)==d+1}
            for c,y in cs.items():lhs=p_add(lhs,Ps[c],-y)
            assert not lhs
            syz.append((a,b,i,j,cs))
    for node in nodes:
        pt=[t*y for y in node]
        deriv=[[p_val(p_diff(P,j),pt)for P in Ps.values()]for j in range(q)]
        assert rk(deriv)==q
        for a,b,i,j,cs in syz:
            for v,di in enumerate(deriv):
                mp=dict(zip(boundary,di))
                assert pt[j]*mp[a]-pt[i]*mp[b]==sum(y*mp[c]for c,y in cs.items())
    return dict(q=q,d=d,nodes=len(nodes),syzygies=len(syz),gradient_rows=q*len(nodes),
                linear_syzygy_differentials=len(syz)*q*len(nodes))

def rkmod(A,p):
    A=[list(a)for a in A];idx=0
    for j in range(len(A[0])):
        z=next((i for i in range(idx,len(A))if A[i][j]%p),None)
        if z is None:continue
        A[idx],A[z]=A[z],A[idx]
        y=pow(A[idx][j]%p,-1,p)
        for i in range(idx+1,len(A)):
            c=A[i][j]*y%p
            if c:A[i]=[(a-c*b)%p for a,b in zip(A[i],A[idx])]
        idx+=1
        if idx==len(A):break
    return idx

def finite_baselines(q,d,p):
    U=[a for a in degset(q,d+1)if sum(a)==d+1];idx={x:i for i,x in enumerate(U)}
    tuples=[(idx[a],idx[diag_move(diag_move(a,i,-1),j,1)],i,j)
            for a in U for i,j in product(range(q),repeat=2)if a[i] and i!=j]
    cnt=0
    for x in product(range(p),repeat=q):
        if not any(x):continue
        A=[]
        for a,b,i,j in tuples:
            row=[0]*len(U);row[a]=x[j];row[b]=-x[i]%p
            A.append(row)
        assert rkmod(A,p)==len(U)-1
        cnt+=1
    return cnt

sizes=[(2,1),(2,2),(2,4),(2,6),(3,2),(3,4)]
vals=[direct_eval(q,d,t)for q,d in sizes for t in (Q(1,8),Q(1,64))]
syzs=[symbolic_grid(q,d,Q(1,8))for q,d in sizes]
alls=sum(finite_baselines(q,d,p)for q,d in [(2,1),(2,2),(2,5),(3,1),(3,3)]for p in (2,3,5,7))
ans=dict(status='PASS',evaluations=vals,syzygy_fixtures=syzs,singular_gap_rank_fixtures=alls,
         exact_tensor_entries=sum(x['coefficients']for x in vals),
         exact_syzygy_differentials=sum(x['linear_syzygy_differentials']for x in syzs))
Path(__file__).with_name('result.json').write_text(json.dumps(ans,indent=2)+'\n')
print(json.dumps({k:v for k,v in ans.items()if k not in ('evaluations','syzygy_fixtures')}))
