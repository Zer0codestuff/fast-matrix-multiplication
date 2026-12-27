#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product, permutations
from collections import Counter
from functools import lru_cache
import random,json
rng=random.Random(1249);c=Counter()

def trim(p):
    p=list(p)
    while len(p)>1 and p[-1]==0:p.pop()
    return p

def divpoly(a,b):
    a=trim(a);b=trim(b);q=[0]*max(1,len(a)-len(b)+1)
    while len(a)>=len(b) and any(a):
        assert a[-1]%b[-1]==0;i=len(a)-len(b);v=a[-1]//b[-1];q[i]=v
        for j,t in enumerate(b):a[i+j]-=v*t
        a=trim(a)
    assert not any(a);return trim(q)
@lru_cache(None)
def cyc(N):
    p=[-1]+[0]*(N-1)+[1]
    for i in range(1,N):
        if N%i==0:p=divpoly(p,cyc(i))
    return tuple(p)

def reduce(poly,N):
    q=list(poly);f=cyc(N)
    for i in range(len(q)-1,len(f)-2,-1):
        a=q[i]
        if a:
            j=i-(len(f)-1)
            for k,t in enumerate(f):q[j+k]-=a*t
    r=q[:len(f)-1]; assert all(x==0 for x in r[1:]);return r[0]

pairs=[((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]
cpairs=[((0,2),(1,3)),((0,3),(1,2))]
def matched(p,x):return all(x[i]==x[j] for i,j in p)

def pattern(t):
    d={};out=[]
    for x in t:
        if x not in d:d[x]=len(d)
        out.append(d[x])
    return tuple(out)
patterns=sorted({pattern(t) for t in product(range(4),repeat=4)})
def valid(t,real):
    if real:return all(v%2==0 for v in Counter(t).values())
    return Counter(t[:2])==Counter(t[2:])

def haar(d,r,col,real):
    ps=pairs if real else cpairs
    return sum((F(d+1 if i==j else -1,d*(d-1)*(d+2)) if real else F(d if i==j else -1,d*(d*d-1)))
               for i,p in enumerate(ps) for j,q in enumerate(ps) if matched(p,r) and matched(q,col))

def walsh_bit(i,j):return (-1)**((i&j).bit_count())
@lru_cache(None)
def avg(d,r,col,mode):
    real=mode!='complex'
    if not valid(r,real) or not valid(col,real):return F(0)
    num_r=max(r)+1;num_c=max(col)+1
    p_r=list(permutations(range(d),num_r));p_c=list(permutations(range(d),num_c))
    if not p_r or not p_c:return F(0)
    den=len(p_r)*len(p_c)
    if mode=='identity':
        return F(sum(all(A[r[k]]==B[col[k]] for k in range(4)) for A in p_r for B in p_c),den)
    if mode=='hadamard':
        val=sum(prod4([walsh_bit(A[r[k]],B[col[k]]) for k in range(4)]) for A in p_r for B in p_c)
        return F(val,den*d*d)
    if mode=='complex':
        terms=[0]*d
        for A in p_r:
            for B in p_c:
                z=sum((1 if j<2 else -1)*A[r[j]]*B[col[j]] for j in range(4));terms[z%d]+=1
        return F(reduce(terms,d),den*d*d)
    assert mode=='dct';N=4*d;terms=[0]*N
    for A in p_r:
        for B in p_c:
            rows=[A[r[k]] for k in range(4)];cols=[B[col[k]] for k in range(4)]
            fact=2**(sum(j!=0 for j in cols)//2)
            for signs in product((-1,1),repeat=4):
                k=sum(s*(2*i+1)*j for s,i,j in zip(signs,rows,cols));terms[k%N]+=fact
    return F(reduce(terms,N),den*16*d*d)

def prod4(it):
    a=1
    for b in it:a*=b
    return a
@lru_cache(None)
def moment(d,r,col,mode):
    real=mode!='complex'
    if not valid(r,real) or not valid(col,real):return F(0)
    alpha=F(1,d) if mode=='complex' else (F(0) if mode=='hadamard' else (F(1,2)-F(1+(d%2==0),2*d))/(d-1))
    h=F(2,d+(1 if mode=='complex' else 2));p=(1-h)/(1-alpha)
    monode='idreal' if real else 'idcomplex'
    # Identity middle: same label mapping in row and column; independent phases.
    nr=max(r)+1;nc=max(col)+1
    A=list(permutations(range(d),nr));B=list(permutations(range(d),nc))
    mid=F(sum(all(x[r[k]]==y[col[k]] for k in range(4)) for x in A for y in B),len(A)*len(B))
    return (1-p)*mid+p*avg(d,r,col,mode)

for mode,ds in [('hadamard',(2,4,8,16)),('dct',(2,3,4,5,6,7,9,10)),('complex',(2,3,4,5,6,7,9,10,12))]:
    real=mode!='complex'
    for d in ds:
        for r,col in product(patterns,repeat=2):
            if max(r)>=d or max(col)>=d:continue
            v=moment(d,r,col,mode);expected=haar(d,r,col,real)
            assert v==expected,(mode,d,r,col,v,expected)
            c['all_equality_pattern_fourth_moments']+=1
        # All actual indexed cells for d<=4; use cached normalized patterns.
        if d<=4:
            for r in product(range(d),repeat=4):
                for col in product(range(d),repeat=4):
                    assert moment(d,pattern(r),pattern(col),mode)==haar(d,r,col,real)
                    c['literal_indexed_fourth_cells']+=1
        # Actual second moment: contraction of two of the indexed factors.
        for i,j in product(range(d),repeat=2):
            got=sum(moment(d,pattern((i,s,i,s)),pattern((j,0,j,0)),mode) for s in range(d))
            assert got==F(1,d);c['literal_second_moment_contractions']+=1

# Exact independent calculation of all-input MSE by expanding every literal
# coefficient product, then using the verified actual design moments.
def normsq(xs):return sum(int(z.real)**2+int(z.imag)**2 for z in xs)
def sq(z):return normsq([z])
def trace(M):return sum(M[i][i] for i in range(len(M)))

def direct(d,row,M,col,mode):
    terms=[(a,b,i,j,row[i]*M[a][b]*col[j]) for a,b,i,j in product(range(d),repeat=4) if row[i]*M[a][b]*col[j]!=0]
    out=F(0);imag=F(0)
    for a,b,i,j,v in terms:
        for aa,bb,ii,jj,w in terms:
            # r V* M V c: conj(V[a,i]) V[b,j], and conjugate other term.
            rr=pattern((b,aa,a,bb));cc=pattern((j,ii,i,jj));z=v*w.conjugate()
            e=moment(d,rr,cc,mode);out+=int(z.real)*e;imag+=int(z.imag)*e
    assert imag==0
    return out

def sector(M,real):
    d=len(M);mass=normsq([x for row in M for x in row]);sc=F(sq(trace(M)),d)
    if not real:return sc,F(mass)-sc,F(0)
    sym=F(sum(sq(M[i][j]+M[j][i]) for i,j in product(range(d),repeat=2)),4)-sc
    skew=F(sum(sq(M[i][j]-M[j][i]) for i,j in product(range(d),repeat=2)),4)
    assert sc+sym+skew==mass
    return sc,sym,skew

def predicted(d,P,Q,C,real):
    C0,Cs,Ca=C
    if real:return C0*Q/d+Cs*((P+Q)/2-Q/d)/F(d*(d+1)//2-1)+Ca*((P-Q)/2)/F(d*(d-1)//2)
    return C0*Q/d+Cs*(P-Q/d)/(d*d-1)
for mode,d in [('hadamard',2),('hadamard',4),('dct',3),('complex',2),('complex',3)]:
    real=mode!='complex'
    def rnd():return complex(rng.randrange(-2,3),0 if real else rng.randrange(-2,3))
    for _ in range(8):
        row=[rnd() for i in range(d)];col=[rnd() for i in range(d)];M=[[rnd() for j in range(d)] for i in range(d)]
        P=F(normsq(row)*normsq(col));Q=F(sq(sum(a*b for a,b in zip(row,col))))
        C=sector(M,real)
        got=direct(d,row,M,col,mode)
        assert got==predicted(d,P,Q,C,real),(mode,d,got,predicted(d,P,Q,C,real))
        # q=P/d input using e1 and all-ones gives exactly mass*P/d².
        specialrow=[1+0j]+[0j]*(d-1);specialcol=[1+0j]*d
        got=direct(d,specialrow,M,specialcol,mode)
        assert got==F(sum(C),d)
        c['actual_bilinear_covariance_cases']+=2
    for _ in range(12):
        m,n=2,3;U=[[rnd() for j in range(d)] for i in range(m)];V=[[rnd() for j in range(n)] for i in range(d)];W=[[rnd() for j in range(n)] for i in range(m)]
        raw=normsq([z for r in U for z in r])*normsq([z for r in V for z in r])*normsq([z for r in W for z in r]);C=[F(0)]*3
        for a,b,i,j in product(range(m),range(n),range(m),range(n)):
            M=[[W[a][b]*U[i][l]*V[t][j] for t in range(d)] for l in range(d)]
            for s,x in enumerate(sector(M,real)):C[s]+=x
        assert sum(C)==raw
        uv=[[sum(U[i][l]*V[l][j] for l in range(d)) for j in range(n)] for i in range(m)]
        assert C[0]==F(normsq([z for r in uv for z in r])*normsq([z for r in W for z in r]),d)
        assert C[0]<=F(raw,d)
        assert predicted(d,F(d),F(1),C,real)==F(raw,d)
        c['literal_rank_one_mass_sector_checks']+=1
# Rational invocation probabilities and entropy-moment sums across sizes.
for d in range(2,401):
    alpha=(F(1,2)-F(1+(d%2==0),2*d))/(d-1);h=F(2,d+2);p=(1-h)/(1-alpha)
    assert 0<p<=1;assert (1-p)+p*alpha==h
    assert p>=F(d,d+2)
    pc=F(d,d+1);assert 1-pc+pc/d==F(2,d+1)
    c['all_dimension_exact_mixing_probabilities']+=1
print(json.dumps(dict(sorted(c.items())),sort_keys=True,indent=2))
