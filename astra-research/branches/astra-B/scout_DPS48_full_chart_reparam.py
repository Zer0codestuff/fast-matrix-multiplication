"""Find a rational parameter instead of assuming one chosen chart coordinate."""
from pathlib import Path
import numpy as np
from random import Random
import sys,time,json
from verify_DPS48_full_chart_rational import fits,fg,verify
from reconstruct_DPS48_full_tangent import get_data
from itertools import product

def uv(a,b,p,n):
    V=[0]*n
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b[:n-i]):
                if y:V[i+j]=(V[i+j]+x*y)%p
    return V
def inv_series(a,p,n):
    assert a[0]%p
    v=pow(int(a[0])%p,-1,p);V=[v]+[0]*(n-1)
    for i in range(1,n):V[i]=(-v*sum(a[j]*V[i-j]for j in range(1,i+1)))%p
    return V
def reparam(a,p):
    n=len(a)
    if a[1]%p==0:return
    q=pow(int(a[1])%p,-1,p)
    a=[0]+[(int(v)*q)%p for v in a[1:]]
    return tuple(a)
def compose_powers(f,p):
    n=len(f);g=[0,1]+[0]*(n-2)
    for i in range(2,n):
        U=g[:];y=0
        for k in range(2,i+1):
            U=uv(U,g,p,i+1);y+=f[k]*U[i]
        g[i]=-y%p
    R=np.array([[1]+[0]*(n-1)]+[[0]*n for _ in range(n-1)],dtype=np.int64)
    for a in range(1,n):R[:,a]=uv(R[:,a-1].tolist(),g,p,n)
    return R
def run(name,deg,axis,cap=180,custom=0):
    K=name+('-custom'if custom else '');D=Path('.')
    A=[json.loads(P.read_bytes())for P in sorted(D.glob(f'DPS48-FULL-CHART-FORMAL-{K}-p*-order{deg}-count*.json'))];pr=[B['prime']for B in A];assert len(pr)>=2
    G=[B['axes'][axis]for B in A]
    n=min(B['orders']for B in G)+1
    V=[]
    for B in G:
        M=np.zeros((n,2304),dtype=np.int64)
        for k,R in enumerate(B['series'][:n]):
            for i,x in R:M[k,i]=x
        V.append(M)
    X0=V[0];probe=[i for i in range(2304)if any(X0[1:,i])]
    L=[i for i in probe if fits([list(map(int,X[:,i]))for X in V],pr)is None]
    P0=pr[0];R=Random(464199+axis)
    R.shuffle(L);R.shuffle(probe)
    S=tuple(dict.fromkeys((*L[:24],*probe[:10])));SS=[X[:,S]for X in V]
    scalar=[];used=set()
    def event(i,j,X,p):
        if j==-1:A=X[:,i].tolist()
        elif j>=0:A=uv(X[:,i].tolist(),inv_series(X[:,j].tolist(),p,n),p,n)
        else:A=((X[:,i]+X[:,-j-2])%p).tolist()
        return reparam(A,p)
    def accept(i,j):
        q=event(i,j,X0,P0)
        if q is None or q in used:return
        used.add(q);scalar.append((i,j))
    # Prefer coefficient ratios in the same factor, with nonzero base pivot.
    for i in reversed(probe):
        if X0[1,i]:accept(i,-1)
    for i in probe:
        piv=[j for j in range(16*(i//16),16*(i//16+1))if X0[0,j]]
        for j in piv[:4]:accept(i,j)
    for x in range(min(480,len(probe)**2)):
        i,j=R.sample(probe,2);accept(i,-2-j)
    scored=[];t0=time.monotonic();F0,D0=get_data(name)
    for i,j in scalar[:cap]:
        U=[]
        for X,p in zip(V,pr,strict=True):
            f=event(i,j,X,p)
            if f is None:break
            U.append(compose_powers(f,p))
        if len(U)!=len(pr):continue
        L=[(W@X)%p for W,X,p in zip(U,SS,pr,strict=True)]
        s=[];b=0
        for k in range(len(S)):
            v=fits([list(map(int,X[:,k]))for X in L],pr)
            if v:
                s.append(len(v[0])+len(v[1])-2);b+=1
        scored.append((b,-sum(s),i,j,U))
    scored.sort(key=lambda t:(-t[0],-t[1],t[2],t[3]));print('probe',axis,len(scalar),len(scored),[(a,b,i,j)for a,b,i,j,U in scored[:12]],time.monotonic()-t0,flush=True)
    out=[]
    for _,__,i,j,PW in scored[:12]:
        R=[(U@X)%p for U,X,p in zip(PW,V,pr,strict=True)]
        T=[fits([list(map(int,X[:,i0]))for X in R],pr)for i0 in range(2304)]
        k=sum(x is not None for x in T);Y=dict(axis=axis,parameter=(i,j),fits=k,checked_orders=n-1)
        if k==2304:
            V0=[(fg(u),fg(v))for u,v in T]
            assert all(a[0]/b[0]==F0[k//768][k//16%48][k%16]for k,(a,b)in enumerate(V0))
            q,E=verify(V0,D0);Y.update(polynomial_denominator_degree=q,exact_bad_entries=len(E))
            if not E:Y['rational_curve']=[(list(map(str,a)),list(map(str,b)))for a,b in T]
        print({k:v if k!='rational_curve'else len(v)for k,v in Y.items()},time.monotonic()-t0,flush=True);out.append(Y)
        if Y.get('rational_curve'):break
    Path(f'DPS48-FULL-CHART-REPARAM-{K}-axis{axis}-order{deg}-cap{cap}.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1],*map(int,sys.argv[2:]))
