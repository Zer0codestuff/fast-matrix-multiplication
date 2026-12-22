"""Finite QA for polynomial private matched tapes and digit-cover lemma."""
from itertools import product

IRRED={4:0b10011,6:0b1000011,8:0b100011011}
def field(L):
    q=1<<L; f=IRRED[L]
    def mul(a,b):
        x=0
        while b:
            if b&1:x^=a
            a<<=1;b>>=1
            if a&q:a^=f
        return x
    M=[[mul(a,b) for b in range(q)] for a in range(q)]
    for a in range(1,q):assert len(set(M[a]))==q
    I=[0]+[M[a].index(1) for a in range(1,q)]
    P=[[1]*q for _ in range(q)]
    for a in range(q):
        for j in range(1,q):P[a][j]=M[P[a][j-1]][a]
    return M,I,P

def digits(L,a,w):
    Q=1<<L;D=(1<<a)-1
    assert (w-1)*D<Q-1
    e={(i*D)%(Q-1) for i in range(-w+1,w) if i}
    U=set()
    for x in e:
        y=x
        while y:U.add(y);y=(y-1)&x
    return sorted(U|{0})

def pivot(A,M,I):
    E={}; ids=[]
    for j,row in enumerate(A):
        x=list(row)
        for i,v in E.items():
            if x[i]:
                t=x[i];x=[a^M[t][b] for a,b in zip(x,v)]
        i=next((k for k,z in enumerate(x) if z),None)
        if i is not None:
            E[i]=[M[z][I[x[i]]] for z in x];ids.append(j)
    return ids

def run(L,a,w):
    q=1<<L;D=(1<<a)-1
    M,I,P=field(L);H=digits(L,a,w);d=len(H)
    V=[[P[y][j] for j in H] for y in range(q)]
    S=pivot(V,M,I);assert len(S)==d<q
    T=[i for i in range(q) if i not in set(S)]
    count=0
    for i in T:
        # Route f by subtracting its polynomial interpolant read off on S.
        # For off-diagonal lanes, literal factors equal (y-i)^e everywhere
        # and binomial expansion in char2 supplies that interpolant directly.
        for p,r in product(range(w),repeat=2):
            u,v=p*D,(-r*D)%(q-1)
            e=(p-r)*D%(q-1)
            if p==r:
                for y in range(q):
                    val=M[P[y^i][u]][P[y^i][v]] if y!=i else 0
                    assert val==int(y!=i)
                    if y in S: assert val==1
                    count+=1
                continue
            assert e in H and i not in S
            ns=[];z=e
            while z:
                assert z in H;ns.append(z);z=(z-1)&e
            ns.append(0)
            coef=[P[i][e-z] for z in ns]
            for y in range(q):
                val=M[P[y^i][u]][P[y^i][v]] if y!=i else 0
                interp=0
                for z,c in zip(ns,coef):interp^=M[c][P[y][z]]
                assert val==interp
                count+=1
    print(f"F2^{L}, step={D}, width={w}: helper {d}, targets {len(T)}, {count} exact diagonal coefficient evaluations")

def carry(L,R,b):
    a=L//R;Q=1<<a;X=Q-1
    assert a+b<=R*a
    gap=(R+1).bit_length()
    if (1<<(gap-1))>R:gap-=1
    j0=(R-1).bit_length()
    checked=0
    for m in range(1,1<<b):
        e=m*X; bl=[e>>(a*i)&X for i in range(R)]
        assert sum(bl)%X==0 and 0<sum(bl)//X<R
        for j in range(j0,a-gap+1):
            assert not all(not (v>>j & ((1<<gap)-1)) for v in bl)
            checked+=1
    print(f"carry L={L} R={R} b={b}: {checked} forbidden-window checks")

run(4,1,7)
run(6,2,12)
run(8,3,18)
carry(18,3,11)
carry(28,4,19)
