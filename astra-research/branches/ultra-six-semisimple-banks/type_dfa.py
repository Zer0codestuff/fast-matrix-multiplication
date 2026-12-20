#!/usr/bin/env python3
"""Finite exact tensor-power crops with bitset automata and support replay."""
from spectral_atlas import *
from itertools import product,combinations
import heapq,time
OUT=Path(__file__).resolve().parent


def word(i,S,k):
    z=[0]*k
    for j in reversed(range(k)):i,z[j]=divmod(i,S)
    return tuple(z)


def number(x,F):
    z=0
    for u in x:z=z*F+u
    return z


def prefix_board(T,S,k):
    r=len(T);D=S**k;W=tuple(word(i,S,k)for i in range(D));Q=[]
    for h in range(3):
        f=[tuple(i for i,(*U,)in enumerate(T)if u in U[h+1])for u in range(S*S)];M={};A=[]
        for x in W:
            row=[]
            for y in W:
                z=tuple(f[u*S+v]for u,v in zip(x,y))
                b=M.get(z)
                if b is None:
                    b=0
                    for t in product(*z):b|=1<<number(t,r)
                    M[z]=b
                row.append(b)
            A.append(row)
        Q.append(tuple(map(tuple,A)))
    return tuple(Q),W


def OR(L):
    y=0
    for x in L:y|=x
    return y


def mode(B,I,J):return OR(B[i][j]for i in I for j in J)


def cost(B,sets):return (mode(B[0],sets[0],sets[1])&mode(B[1],sets[1],sets[2])&mode(B[2],sets[2],sets[0])).bit_count()


def compile_raw(T,S,k,B,W,sets):
    n=len(sets[0]);Q=[tuple(W[i]for i in L)for L in sets];V=[];D=len(T)
    area=mode(B[0],sets[0],sets[1])&mode(B[1],sets[1],sets[2])&mode(B[2],sets[2],sets[0]);r=area.bit_count()
    while area:
        bit=area&-area;area^=bit;L=word(bit.bit_length()-1,D,k);w=math.prod(T[l][0]for l in L);U=[]
        for h in range(3):
            Y={}
            for i,j in product(range(n),repeat=2):
                z=Q0=Q[h][i];W0=Q[(h+1)%3][j]
                a=math.prod(T[l][h+1].get(x*S+y,0)for l,x,y in zip(L,z,W0))
                if a:Y[i*n+j]=a
            if not Y:raise AssertionError((h,L,sets))
            U.append(Y)
        V.append((w,*U))
    assert len(V)==r
    return V


def types(W,n):
    J=defaultdict(list)
    for i,x in enumerate(W):J[tuple(sorted(Counter(x).items()))].append(i)
    return [tuple(U)for U in J.values()if len(U)==n]


def optimize(B,W,n,o):
    D=len(W);assert D>=n;rng=random.Random(o.seed);pool=[];cap=o.pool;seen=set();tests=0;minimum=D**3+1
    def store(K,z=None):
        nonlocal minimum,tests
        K=tuple(tuple(sorted(x))for x in K)
        if z is None:z=cost(B,K);tests+=1
        if z<minimum:minimum=z
        if K in seen:return
        seen.add(K);p=(-z,K)
        if len(pool)<cap:heapq.heappush(pool,p)
        elif z<-pool[0][0]:heapq.heapreplace(pool,p)
    C=types(W,n)
    for U in C:
        for V in C:
            for Z in C:store((U,V,Z))
    store([list(range(n))for h in range(3)])
    for it in range(o.restarts):
        if pool and it%3:
            _,K=rng.choice(pool);L=[list(x)for x in K]
            for j in range(it%7+1):
                h=rng.randrange(3);i=rng.randrange(n);L[h][i]=rng.choice(tuple(set(range(D))-set(L[h])))
        else:L=[rng.sample(range(D),n)for h in range(3)]
        zz=cost(B,L);tests+=1;store(L,zz)
        for sweep in range(o.sweeps):
            hs=list(range(3));rng.shuffle(hs);improved=False
            for h in hs:
                q=(h+1)%3;s=(h+2)%3;F=B[h];G=B[s];H=mode(B[q],L[q],L[s]);z=tuple(OR(F[i][j]for j in L[q])for i in range(D));w=tuple(OR(G[j][i]for j in L[s])for i in range(D));P=set(L[h]);opts=[]
                for i in range(n):
                    u=OR(z[k]for k in L[h]if k!=L[h][i]);v=OR(w[k]for k in L[h]if k!=L[h][i])
                    for j in range(D):
                        if j not in P:
                            c=((u|z[j])&(v|w[j])&H).bit_count();tests+=1
                            opts.append((c,rng.random(),i,j))
                if not opts:continue
                c,_,i,j=min(opts);old=L[h][i]
                if c<zz or not improved and sweep%3==2 and c==zz:
                    improved=improved or c<zz;L[h][i]=j;zz=c;store(L,zz)
            if not improved and sweep%3==1:break
    return sorted((-u,K)for u,K in pool),dict(tested=tests,unique=len(seen),raw_best=minimum,type_classes=len(C))


def primitive(V):
    R=[]
    for w,*U in V:
        A=[]
        for H in U:
            b=math.lcm(*(x.denominator for x in H.values()));d=math.gcd(*(int(x*b)for x in H.values()));assert d
            w*=Q(d,b);A.append({i:int(x*b)//d for i,x in H.items()})
        R.append((w,*A))
    return R


def go(f,S,k,n,o):
    d,T=load(f);assert d==(S,)*3;e.verify(d,T);B,W=prefix_board(T,S,k)
    R,G=optimize(B,W,n,o)
    print(json.dumps(dict(source=f.name,layers=k,source_base=S,target=n,ambient=S**k,**G,raw_top=[r for r,K in R[:12]])),flush=True)
    H=[]
    for r,K in R[:o.replays]:
        V=compile_raw(T,S,k,B,W,K);assert len(V)==r
        H.append((min(p_rank(V,n,h)for h in range(3)),r,K,V))
    H.sort(key=lambda t:t[:3]);best=len(T)**k
    for _,r,K,V in H[:o.exacts]:
        e.verify((n,)*3,V);U,log=e.reduction(V,(n,)*3);U=primitive(U);e.verify((n,)*3,U)
        if len(U)<best:
            best=len(U);ring='Z'if all(w.denominator==1 for w,*Z in U)else'Q';p=OUT/f'{n}x{n}x{n}_r{best}_{ring}_dfa-{k}-{f.name.split(".")[0]}.fmm.gz'
            if o.export:writes(p,(n,)*3,U)
            print(json.dumps(dict(source=f.name,layers=k,n=n,raw=r,rank=best,ring=ring,witness=p.name,brent=n**6,vertices=K)),flush=True)
            if n==4 and (best<=47 or best==48 and ring=='Z')or n==5 and best<93 or n==6 and best<153 or n==7 and (best<246 or best<248 and ring=='Z')or n==8 and (best<336 or best<343 and ring=='Z'):break

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('spec',nargs='+');a.add_argument('--seed',type=int,default=14245);a.add_argument('--restarts',type=int,default=280);a.add_argument('--sweeps',type=int,default=14)
    a.add_argument('--pool',type=int,default=32);a.add_argument('--replays',type=int,default=15);a.add_argument('--exacts',type=int,default=4);a.add_argument('--export',action='store_true');o=a.parse_args()
    for a0 in o.spec:
        S,k,n,f=a0.split('::');go(Path(f),int(S),int(k),int(n),o)
