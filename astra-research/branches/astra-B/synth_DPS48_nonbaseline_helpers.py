"""One exact nonpalette vector can replace two live value gates; fixed factors."""
from pathlib import Path
from itertools import combinations
from math import gcd,lcm
from fractions import Fraction as F
import sys,time,json
from slp_tools import parse,prune,transpose,fmt,calc,info,tensor_ok
HERE=Path(__file__).absolute().parent

def build(S):
    U,Y=calc(S);D=lcm(*(x.denominator for v in U+Y for x in v));n=S['nin']
    def can(V):
        x=next((x for x in V if x),0);w=1 if x>=0 else -1
        return tuple(v*w for v in V),w
    def prim(V):
        g=gcd(*V);return tuple(v//g for v in V)if g else V
    def term(a,b,s=1):return can(tuple(x+s*y for x,y in zip(a,b,strict=True)))
    def conv(V):return can(tuple(int(v*D)for v in V))
    L=tuple(dict.fromkeys(conv(v)[0]for v in U if any(v)));I={v:i for i,v in enumerate(L)}
    assert len(L)==len(U),(len(L),len(U))
    PP=[conv(V)for V in Y];outs=[(I[V],s)for V,s in PP];target=sum(1<<j for j in {i for i,s in outs})
    R=[];H={};C={}
    for i,W in enumerate(L):
        p=prim(W);C.setdefault(p,[]).append(i)
    for j,k in combinations(range(len(L)),2):
        V,W=L[j],L[k]
        for s in (-1,1):
            X,e=term(V,W,s)
            if not any(X):continue
            if X not in I:H.setdefault(X,[]).append((j,k,e,s*e))
            else:
                q=I[X]
                if q>=n:R.append(((1<<j)|(1<<k),1<<q,(q,j,k,e,s*e)))
    def ratio(U,V):
        k=next(i for i,t in enumerate(V)if t)
        return F(U[k],V[k])
    for K in C.values():
        for j,k in combinations(K,2):
            R.extend(((1<<a,1<<b,(b,a,ratio(L[b],L[a])))for a,b in ((j,k),(k,j))if b>=n))
    cand={}
    for X,Z in H.items():
        Y=[];p=prim(X)
        for j in C.get(p,[]):
            if j<n:continue
            a=ratio(L[j],X);Y.append((j,a))
        for j,W in enumerate(L):
            for s in (-1,1):
                V,e=term(X,W,s)
                k=I.get(V)
                if k is None or k<n:continue
                Y.append((k,j,e,s*e))
        if Y:cand[X]=(Z,Y)
    return L,n,R,cand,target,outs,C,H,prim,ratio,D

def mode(S):
    L,n,R,H,target,outs,C,ALL,prim,ratio,D=build(S);r=len(L);N=(1<<r)-1;G=1<<r;inp=(1<<n)-1
    deletable=[i for i in range(n,r)if not (target>>i&1)]
    def flow(N,EX,record=False):
        V=inp;Q=[]
        while 1:
            W=V
            for a,b,o in R:
                if not (b&V)and b&N and a&V==a:V|=b;Q.append(o)if record else None
            for a,b,o in EX:
                if not (b&V)and b&N and a&V==a:V|=b;Q.append(o)if record else None
            if V&target==target:return Q if record else True
            if W==V:return None
    def witness(EX,q):
        nodes=list(S['nodes'][:n]);M={i:i for i in range(n)}
        for w in q:
            i,j,*U=w
            if len(U)==1:n0=('sca',M[j],U[0])
            else:k,e,s=U;n0=('add',(M[j],F(e)),(M[k],F(s)))
            M[i]=len(nodes);nodes.append(n0)
        t=prune(dict(nin=n,nodes=nodes,outputs=[(M[i],F(s))for i,s in outs]))
        assert calc(t)[1]==calc(S)[1]
        return t
    U=flow(N,[],1);assert U
    counts={};tested=0;t0=time.monotonic()
    for X,(H0,H1)in H.items():
        E=[((1<<j)|(1<<k),G,(r,j,k,e,s))for j,k,e,s in H0]
        for j in C.get(prim(X),[]):
            E.append((1<<j,G,(r,j,ratio(X,L[j]))))
        for k,*W in H1:
            if len(W)==1:E.append((G,1<<k,(k,r,W[0])))
            else:j,e,s=W;E.append((G|(1<<j),1<<k,(k,r,j,e,s)))
        cand=sorted({k for a,b,(k,*w)in E if k in deletable})
        # At least one additionally reachable missing baseline value cannot
        # itself be re-generated, so try every baseline singleton if needed.
        q=[i for i in deletable if flow((N|G)^(1<<i),E)]
        counts[len(q)]=counts.get(len(q),0)+1;tested+=len(deletable)
        for i,j in combinations(q,2):
            P=flow((N|G)^((1<<i)|(1<<j)),E,1)
            if P:
                C0=witness(E,P);return C0,dict(novel=list(X),denominator=D,removed=(i,j),nodes_before=r-n,nodes_after=len(C0['nodes'])-n,seconds=time.monotonic()-t0,checked=tested)
    return None,dict(baseline=r-n,dictionary=len(ALL),useful=len(H),tested=tested,counts=counts,seconds=time.monotonic()-t0)
def run(prefix):
    T=[parse(HERE/(prefix+f'-{j}.slp'),16,48)for j in ('L','R','Pt')];R=[]
    assert tensor_ok(calc(T[0])[1],calc(T[1])[1],calc(transpose(T[2]))[1])==[0,0,0]
    for k,S in enumerate(T):
        U,J=mode(S);R.append(J);print(k,J,flush=True)
        if U:
            T[k]=U;assert tensor_ok(calc(T[0])[1],calc(T[1])[1],calc(transpose(T[2]))[1])==[0,0,0]
            print('FOUND',prefix,k,flush=True)
            for name,A in zip(('L','R','Pt','P'),(*T,transpose(T[2])),strict=True):
                Path(f'DPS48-NONPALETTE-ONE-{prefix}-{name}.slp').write_text(fmt(A))
    D=dict(source=prefix,phases=R,total=sum(sum(info(A).values())for A in T)+32,tensor_ok=True,scope='one novel exact value generated from any two prior values or a rational scale, no rescaling of target factors, alternate DAGs in old plus new value set')
    Path('DPS48-NONPALETTE-ONE-'+prefix+'.json').write_text(json.dumps(D,indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1])
