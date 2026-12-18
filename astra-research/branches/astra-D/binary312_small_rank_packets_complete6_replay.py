from binary312_small_rank_packets import *
from binary312_pair_dep import Quotient
from functools import lru_cache

def compress(P):
    K=[[]for h in range(3)]
    for h in range(3):
        F=Linear()
        for t in P:
            if F.push(t[h]):K[h].append(t[h])
    Q=[Quotient(k) for k in K]
    R=[tuple(Q[h].reduce(t[h])[1]for h in range(3))for t in P]
    return tuple(map(len,K)),R,K

def expand(T,K):
    def rec(k,v):
        x=0
        for j in bits(v):x^=k[j]
        return x
    return [tuple(rec(k,z)for k,z in zip(K,t))for t in T]

@lru_cache(maxsize=60000)
def exact_small(d,tt,cap):
    # A full RREF of any opposite slice space is used, not one candidate's gauge.
    choices=[]
    for h in range(3):
        p,q=(h+1)%3,(h+2)%3
        S=[0]*d[h]
        for t in tt:S[t[h]]^=1<<(t[p]*d[q]+t[q])
        F=list(Linear(S).p.values())
        if len(F)>cap:return None
        count=((1<<d[p])-1)*((1<<d[q])-1)
        choices.append((comb(count, min(count,cap-len(F))),count,h,S,F))
    _,_,h,S,F=min(choices)
    a,b=(h+1)%3,(h+2)%3;p,q=d[a],d[b]
    if cap<=len(F)+1:
        SF=list(span(F))
        C={z:uv for z in SF if z and (uv:=decode(z,q)) is not None}
        if len(Linear(C).p)<len(F) and cap==len(F)+1:
            Q0=Quotient(F);J={}
            for z in SF:
                if not z:continue
                V=Linear((z>>(q*j))&((1<<q)-1) for j in range(p))
                if len(V.p)!=2:continue
                U=Linear(sum((z>>(q*j+i)&1)<<j for j in range(p))for i in range(q))
                assert len(U.p)==2
                for u,v in product(span(list(U.p.values())),span(list(V.p.values()))):
                    if not u or not v:continue
                    y=outer(u,v,q)
                    if decode(z^y,q) is None:continue
                    r,f=Q0.reduce(y)
                    if r:J.setdefault(r,y)
            for y in J.values():
                for v in SF:
                    z=v^y
                    w=decode(z,q)
                    if w is not None:C[z]=w
    else:
        C={outer(x,y,q):(x,y)for x in range(1,1<<p)for y in range(1,1<<q)}
    Q=Quotient(F);classes=defaultdict(list)
    for z in C:classes[Q.reduce(z)[0]].append(z)
    alive=[z for z in classes if z]
    def path(V):
        X=Linear();chosen=[]
        for z in V:
            if X.push(z):chosen.append(z)
        if not span_has(X.p,F):return None
        D1=Quotient(chosen);K=[0]*len(chosen)
        for i,z in enumerate(S):
            r,t=D1.reduce(z);assert not r
            for j in bits(t):K[j]|=1<<i
        W=[]
        for i,z in enumerate(chosen):
            if not K[i]:continue
            u=[0,0,0];u[h]=K[i];u[a],u[b]=C[z];W.append(tuple(u))
        return W
    for m in range(0,cap-len(F)+1):
        for U in combinations(alive,m):
            X=Linear(U)
            if len(X.p)!=m:continue
            I=list(span(list(X.p.values())))
            V=[z for u in I for z in classes.get(u,())]
            W=path(V)
            if W is not None:
                assert len(W)<=cap and exact(W)==set(tt)
                return W
    return None

def span_has(V,R):
    for w in R:
        while w:
            p=w.bit_length()-1
            q=V.get(p)
            if q is None:return False
            w^=q
    return True

def cols(P):
    K={}
    dep=0
    for j,c in enumerate(P):
        r=1<<j
        while c:
            i=c.bit_length()-1
            q=K.get(i)
            if q is None:K[i]=(c,r);break
            c^=q[0];r^=q[1]
        else:dep|=r
    return ((1<<len(P))-1)^dep,len(K)

def peel(T):
    T=list(T);n0=len(T)
    while T:
        X=list(zip(*T));S=[cols(t)for t in X]
        M=(S[0][0]&S[1][0])|(S[0][0]&S[2][0])|(S[1][0]&S[2][0])
        if not M:return T,n0-len(T),[r for _,r in S]
        # All listed slots are independently peelable, one at a time; removing
        # constraints cannot destroy a coloop of any remaining slot.
        T=[t for j,t in enumerate(T)if not(M>>j&1)]
    return T,n0,[0,0,0]

def run(opt):
    A=load_all()[0]
    assert exact(A)==target
    Q=[list(map(int,l.split()))for l in opt.packets.read_text().splitlines()]
    O=[];F=Counter();cases=Counter();temp=[];cores=set();checked=0
    for n,I in enumerate(Q,1):
        P=[A[i]for i in I];R,removed,rank=peel(P)
        cases[removed]+=1
        if not R or max(rank)==len(R):
            continue
        core=tuple(R)
        if core in cores:continue
        cores.add(core)
        d,T,K=compress(R)
        assert max(d)<=len(R)-1
        z=exact_small(d,tuple(sorted(exact(T))),len(R)-1)
        F[d]+=1
        if z is not None:
            W=expand(z,K)+[t for t in P if t not in R]
            Y=reduce([t for j,t in enumerate(A)if j not in I]+W)
            assert len(Y)<313 and exact(Y)==target
            print('FOUND:',I,d,len(Y),flush=True)
            O.append(dict(removed=I,shape=d,new=W,scheme=sorted(Y)))
            if opt.stop:break
        if n%5000==0:print('step',n,exact_small.cache_info(),len(O),flush=True)
    opt.output.write_text(json.dumps(dict(total=len(Q),checked_unique_cores=sum(F.values()),peeled_histogram=sorted(cases.items()),dimensions=[[*k,v]for k,v in sorted(F.items())],stats=list(exact_small.cache_info()),wins=O),indent=2))
if __name__=='__main__':
    P=argparse.ArgumentParser()
    P.add_argument('output',type=Path);P.add_argument('packets',type=Path)
    P.add_argument('--stop',action='store_true');run(P.parse_args())
