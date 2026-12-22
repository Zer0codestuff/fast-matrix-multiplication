from fractions import Fraction as Q
from pathlib import Path
from itertools import product,combinations,accumulate
from contextlib import redirect_stdout
import io,random,sys,json
sys.dont_write_bytecode=True
B=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(B/'f328-replay'))
with redirect_stdout(io.StringIO()):
    from check_graph_circuit_merge_and_spectator import inv,rk

def M(A,B):return [[sum(x*y for x,y in zip(av,bv))for bv in zip(*B)]for av in A]
def add(A,B,sign=1):return [[x+sign*y for x,y in zip(a,b)]for a,b in zip(A,B)]
def block(A,r,c):return [[A[i][j]for j in c]for i in r]
def cat(A,B):return [a+b for a,b in zip(A,B)]
def randmat(rng,m,n):return [[Q(rng.randrange(-4,5),rng.randrange(1,5))for _ in range(n)]for _ in range(m)]
def tri(rng,n):
    A=randmat(rng,n,n)
    for i in range(n):
        for j in range(i):A[i][j]=Q(0)
        A[i][i]=Q(rng.randrange(1,6),rng.randrange(1,5))
    return A
def diag(c):return [[x if i==j else Q(0) for j in range(len(c))]for i,x in enumerate(c)]

def schur(fixture,h,ns):
    rng=random.Random(2741+fixture)
    ranges=[list(range(a,b))for a,b in zip([0]+list(accumulate(ns))[:-1],accumulate(ns))]
    d=sum(ns)
    A=diag([Q(0)]*d)
    for loc,n in zip(ranges,ns):
        P=tri(rng,n)
        for i,j in product(range(n),repeat=2):A[loc[i]][loc[j]]=P[i][j]
    Ai=inv(A);U=randmat(rng,d,h);V=randmat(rng,h,d)
    S=tri(rng,h);Si=inv(S);C=M(V,Ai);B1=add(S,M(C,U))
    W=cat(A,U)+cat(V,B1);Wi=inv(W)
    prof=[[Q(1)]*(d+h)]+[[Q(rng.randrange(-7,8),rng.randrange(1,6))for _ in range(d+h)]for _ in range(10)]
    coeff=0;bad=0;stack=[]
    for e,lv in enumerate(prof):
        K=M(M(W,diag(lv)),Wi)
        D=diag(lv[:d]);H=diag(lv[d:])
        base=M(M(A,D),Ai)
        X=M(add(M(base,U),M(U,H),-1),Si)
        cor=M(X,C)
        cmp=add(base,cor)
        assert cmp==block(K,range(d),range(d))
        assert rk(cor)<=h
        coeff+=d*d
        stack.extend(cor)
        if e and h>=2 and len(set(lv[d:]))>1:
            false_scalar=M(M(add(M(base,U),M(U,diag([lv[d]]*h)),-1),Si),C)
            bad+=cor!=false_scalar
        for i,ai in enumerate(ranges):
            for j,aj in enumerate(ranges):
                d0=block(K,ai,aj);cor0=block(cor,ai,aj)
                baseline=block(base,ai,aj)
                if i!=j:assert not any(map(any,baseline))
                assert d0==add(cor0,baseline)
    assert rk(stack)<=h
    assert h==1 or bad>0
    return dict(host=h,guests=ns,checks=coeff,detects_false_scalar=bad,correction_rank=rk(stack))

def gf2rk(rows):
    basis={}
    for x in rows:
        while x:
            p=x.bit_length()-1
            if p not in basis:
                basis[p]=x
                break
            x^=basis[p]
    return len(basis)

def all_rref(n,q):
    for piv in combinations(range(n),q):
        free=[(i,j)for i,j in product(range(q),range(n))if j>piv[i]and j not in piv]
        for bits in range(1<<len(free)):
            rs=[1<<x for x in piv]
            for t,(i,j) in enumerate(free):
                if bits>>t&1:rs[i]|=1<<j
            orth=[]
            for j in range(n):
                if j in piv:continue
                v=1<<j
                for p,row in zip(piv,rs):
                    if row>>j&1:v|=1<<p
                orth.append(v)
            yield rs,orth

def dimension_test(a,b,E):
    n=a+b
    degrees=sorted([sum(j==v for i,j in E)for v in range(b)]+[0]*a,reverse=True)
    total=0;minrank=[];dist=[]
    for q in range(n):
        local=[];pred=1+len(E)-sum(degrees[:q])
        for P,Z in all_rref(n,q):
            identity=sum(z<<(s*n)for s,z in enumerate(Z))
            assert identity
            es=[sum((1<<i)<<(s*n)for s,z in enumerate(Z)if (z>>(a+j))&1)for i,j in E]
            target=gf2rk([identity]+es)
            loss=0
            for i in range(a):
                N=sum(1<<(a+j)for l,j in E if l==i)
                loss+=q-gf2rk(x&~N for x in P)
            assert target==1+len(E)-loss
            assert target>=pred
            total+=1;local.append(target)
        assert min(local)==pred
        minrank.append(pred);dist.append(len(local))
    return dict(a=a,b=b,p=len(E),checked=total,min_span_by_codim=minrank,subspaces_by_codim=dist)

ran=[schur(1,1,[3,4]),schur(2,2,[3,4,5]),schur(3,4,[2,3,4])]
dimension=[dimension_test(2,2,list(product(range(2),repeat=2))),
           dimension_test(2,3,list(product(range(2),range(3)))),
           dimension_test(3,3,list(product(range(3),repeat=2))),
           dimension_test(3,3,[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)]),
           dimension_test(3,2,[(0,0),(1,0),(1,1)])]
ans=dict(status='PASS',schur=ran,dimension=dimension,
         exact_schur_entries=sum(x['checks']for x in ran),binary_subspaces=sum(x['checked']for x in dimension))
Path(__file__).with_name('result.json').write_text(json.dumps(ans,indent=2)+'\n')
print(json.dumps({k:v for k,v in ans.items()if k not in ('schur','dimension')}))
