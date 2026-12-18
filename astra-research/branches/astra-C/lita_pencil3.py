"""Find local 2x2x2 subtensors in exact rectangular schemes, and split rational pencils."""
from collections import defaultdict, Counter
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
from random import Random
import json, math, sys, subprocess
from lita_exact_block_rank import read,write,chart,dense,normalize,add,BASE,OLD

def mul(A,B):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def scl(A,x):return [[x*v for v in row] for row in A]
def plus(A,B):return [[x+y for x,y in zip(u,v)] for u,v in zip(A,B)]
def det(A):return A[0][0]*A[1][1]-A[0][1]*A[1][0]
def invert(A):return scl([[A[1][1],-A[0][1]],[-A[1][0],A[0][0]]],F(1)/det(A))
I=[[F(1),F(0)],[F(0),F(1)]]

def sqrt_exact(x):
    if x<0:return None
    a=math.isqrt(x.numerator); b=math.isqrt(x.denominator)
    if a*a==x.numerator and b*b==x.denominator:return F(a,b)

def rank1(A):
    for i,j in product(range(2),repeat=2):
        if A[i][j]:
            c=[A[x][j] for x in range(2)];r=[A[i][x]/A[i][j] for x in range(2)]
            assert [[x*y for y in r] for x in c]==A
            return c,r
    return None

def lift(basis,vec):
    w={}
    for j,c in enumerate(vec):
        if c:add(w,basis[j],c)
    return normalize(w)

def pencil(D):
    bs=[];cs=[]
    for i in range(3):
        B,C=chart([dense(row[1+i]) for row in D]);
        if len(B)!=2:return None,None
        bs.append(B);cs.append(C)
    r=[[[F(0) for _ in range(2)] for _ in range(2)] for _ in range(2)]
    for h,row in enumerate(D):
        w=row[0];Z=[cc[h] for cc in cs]
        for (i,u),(j,v),(k,g) in product(*(a.items() for a in Z)):
            r[i][j][k]+=u*v*g*w
    M,N=r
    if det(M):a,b=M,N;rec=((1,0),(0,1))
    elif det(N):a,b=N,M;rec=((0,1),(1,0))
    elif det(plus(M,N)):a,b=plus(M,N),N;rec=((1,-1),(0,1))
    else:return None,'singular'
    X=mul(invert(a),b);tr=X[0][0]+X[1][1];D=tr*tr-4*det(X)
    rt=sqrt_exact(D)
    if rt is None:return None,'nonsquare'
    L=[(tr+rt)/2,(tr-rt)/2]
    if rt:
        P1=scl(plus(X,scl(I,-L[1])),1/rt);Ps=[P1,plus(I,scl(P1,-1))]
    elif X==scl(I,L[0]):Ps=[[[F(1),F(0)],[F(0),F(0)]],[[F(0),F(0)],[F(0),F(1)]]]
    else:return None,'jordan'
    ans=[];V=[]
    for l,P in zip(L,Ps):
        R=mul(a,P);e,f=rank1(R);g=[u+v*l for u,v in rec];
        terms=[lift(B,z) for B,z in zip(bs,(g,e,f))]
        if all(a1 for a1,b1 in terms):ans.append((math.prod(b1 for a1,b1 in terms),*[a1 for a1,b1 in terms]));V.append((g,e,f))
    assert len(ans)==2
    for i,j,k in product(range(2),repeat=3):
        assert r[i][j][k]==sum(g[i]*e[j]*f[k] for g,e,f in V)
    return ans,'split'

def lines(D,ax,seed):
    rs=defaultdict(list)
    for i,row in enumerate(D):rs[row[1+ax]].append(i)
    R=list(rs);n=max(max(v[::2]) for v in R)+1;rng=Random(seed)
    mods=(65521,65519);trip=[tuple(tuple(rng.randrange(p) for _ in range(n)) for j in range(3)) for p in mods];
    s=[str(len(R))]
    for f in R:
        z=dense(f)
        V=[sum(a*v[k] for k,a in z.items())%p for p,tt in zip(mods,trip) for v in tt]
        s.append(' '.join(map(str,V)))
    ans=subprocess.run([str(BASE/'projective_lines.run')],input='\n'.join(s)+'\n',text=True,capture_output=True,check=True)
    return [tuple(rs[R[i]] for i in map(int,l.split())) for l in ans.stdout.splitlines()]

def run(f,seed):
    dims,D=read(f);dead=set();new=[];ct=Counter();seen=set();success=[]
    # Choose any axis to start; axis-0 max-support lines find all triples with globally distinct factors.
    for G in lines(D,0,seed):
        ct['projective_lines']+=1
        for x in combinations(G,3):
            for k in product(*x):
                k=tuple(sorted(k));
                if k in seen:continue
                seen.add(k)
                if dead.intersection(k):continue
                ct['triples']+=1
                res,status=pencil([D[j] for j in k]);
                if status:ct[status]+=1
                if not res:continue
                dead.update(k);new.extend(res);success.append(k)
                print('split',f.name,k,flush=True)
    if success:
        V=[x for i,x in enumerate(D) if i not in dead]+new
        name='x'.join(map(str,dims))+f'_m{len(V)}_pencil3_Q.txt.gz';write(BASE/name,dims,V)
        print('scheme',name,flush=True)
    return dict(file=f.name,counts=dict(ct),splits=success)

if __name__=='__main__':
    files=[Path(z) for z in sys.argv[1:]] or sorted((OLD/'schemes').glob('*_Q.txt.gz'),key=lambda f:int(f.name.split('_')[1][1:]))[:12]
    ans=[run(f,80963) for f in files]
    print([(a['file'],a['counts']) for a in ans],flush=True)
    with (BASE/('C-FMM-14-pencil3-'+str(len(files))+'.json')).open('x') as out:json.dump(ans,out,indent=2);out.write('\n')
