"""Independent audit of T2+cube0: exact forced plane and 101-pivot family."""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction
from sympy import Matrix,symbols,Poly
from fmm_ballard_standard_cyclic_two_fixed import seed
import argparse, json, math
P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
f0=json.loads(Path('C-FMM-209-Ballard-reallocation-cube0-sparse-residual.json').read_text())
f1=json.loads(Path('C-FMM-211-Ballard-reallocation-cube0-reduced-residual.json').read_text())
f2=json.loads(Path('C-FMM-213-Ballard-reallocation-cube0-koszul-fiber.json').read_text())[0]
F,U=seed();terms=[[x.tolist()]*3 for x in F]
for uu in (U[:3],U[3:]):
    for w in range(3):
        for v in uu:
            terms.append([v[(j-w)%3].tolist() for j in range(3)])
terms=terms[11:]+terms[:1]
n=13;m0=0
B=[Matrix(q) for q in f0['basis']]
V=[]
for j in range(3):
    R=Matrix([t[(m0+j)%3] for t in terms[:n]]).T
    I=list(B[j].T.rref()[1]);W=B[j][I,:].inv()*R[I,:]
    assert B[j]*W==R and all(u.q==1 for u in W)
    V.append(W)
def tensor(V):
    N=tuple(q.rows for q in V)
    return {i:sum(math.prod(V[t][j,k] for t,j in enumerate(i)) for k in range(n)) for i in product(*(range(v) for v in N))},N
def concise(T,N):
    for j in range(3):
        N0=N[:j]+N[j+1:]
        assert Matrix([[T[tuple(list(v[:j])+[u]+list(v[j:]))] for v in product(*(range(s) for s in N0))] for u in range(N[j])]).rank()==N[j]
def diff(A,B,C):
    R=A.copy()
    for alpha,x in B.items():
        for beta,y in C.items():
            f=tuple(t+u for t,u in zip(alpha,beta));val=R.get(f,0)-x*y
            if val:R[f]=val
            else:R.pop(f,None)
    return R
def add(A,B,C):
    return diff(A,{q:-v for q,v in B.items()},C)
def replay(T,N,V,K,p,cert,family=None):
    d=len(V);k=len(K);b=N[1];c=N[2];Z=(0,)*(k*d)
    I=list(combinations(range(d),p))
    J=list(combinations(range(d),p+1));dims=(c*len(J),b*len(I))
    if family is not None:assert k==0;Z=(0,0)
    A=[{} for _ in range(dims[0])];C=[set() for _ in range(dims[1])]
    for rr,cc in product(*(range(v) for v in dims)):
        i,u=divmod(rr,c);j,v=divmod(cc,b)
        X=set(J[i]);Y=set(I[j])
        if not Y.issubset(X):continue
        l=(X-Y).pop();sign=(-1)**len(Y&set(range(l)))
        q={}
        if z:=T[V[l],v,u]*sign:q[Z]=Fraction(z)
        for jj,e in enumerate(K):
            if z:=-T[e,v,u]*sign:
                y=(0,)*(l*k+jj)+(1,)+(0,)*(k*d-l*k-jj-1)
                q[y]=Fraction(z)
        if family is not None:
            for e,S in enumerate(family):
                if z:=S[V[l],v,u]*sign:q[(1,0) if e==0 else (0,1)]=Fraction(z)
        if q:A[rr][cc]=q;C[cc].add(rr)
    prod=Fraction(1);cnt=0;free=0
    for op,r,s,v in cert:
      v=Fraction(v)
      if op=='r':
        assert r!=s and A[r] and A[s]
        for j,q in list(A[s].items()):
            g=diff(A[r].get(j,{}),{Z:v},q)
            if g:A[r][j]=g;C[j].add(r)
            else:A[r].pop(j,None);C[j].discard(r)
        free+=1;continue
      if op=='c':
        assert r!=s and C[r] and C[s]
        for i in list(C[s]):
            g=diff(A[i].get(r,{}),{Z:v},A[i][s])
            if g:A[i][r]=g;C[r].add(i)
            else:A[i].pop(r,None);C[r].discard(i)
        free+=1;continue
      assert op=='p' and A[r][s]=={Z:v},(op,r,s,v,A[r].get(s))
      prod*=v;cnt+=1
      for i in C[s]-{r}:
        b0=A[i].pop(s);q={f:c/v for f,c in b0.items()}
        for j in set(A[r])-{s}:
            old=A[i].get(j,{})
            g=diff(old,q,A[r][j])
            if g:A[i][j]=g;C[j].add(i)
            elif old:del A[i][j];C[j].remove(i)
      for j in set(A[r])-{s}:C[j].remove(r)
      A[r]={};C[s]=set()
    return cnt,prod,free,A,C,Z

T,N=tensor(V)
assert N==(8,8,8)
concise(T,N)
first_keep=[0,1,3,5,7];first_drop=[2,6]
cnt,prod,free,A,C,Z=replay(T,N,first_keep,first_drop,2,f0['pivots'])
assert cnt==59 and free==1
x=symbols('x:10')
def polynomial(expr):
    P=Poly(expr,*x,domain='QQ')
    return {e:Fraction(w) for e,w in P.terms() if w}
def extract(q,loc,frames):
    r,s,i,j,sgn=loc
    M=add({},A[r].get(i,{}),A[s].get(j,{}))
    M=diff(M,A[r].get(j,{}),A[s].get(i,{}))
    def normalize(map0):
      R={}
      for e,w in M.items():
        key=map0(e)
        if key is None:continue
        z=R.get(key,0)+w
        if z:R[key]=z
        else:R.pop(key,None)
      return R
    if frames:
        def mp(e):
            if e[1] or e[3]:return None
            return tuple(0 if i in (6,7) else e[i]+e[i-2] if i in (8,9) else e[i] for i in range(len(Z)))
        M=normalize(mp)
    q0=polynomial(q);assert M=={e:Fraction(sgn)*w for e,w in q0.items()},(q,loc,M)
W0=dict(f0['shortlist']);W1=dict(f1['shortlist'])
G0=['x3**2','x1**2 + x1*x3','x6**2 - 2*x6*x8 + x8**2','x7**2 - 2*x7*x9 + x9**2']
G1=['x5**2 - 2*x5 + 1','x5*x9 + x5','x4*x5','x2*x9**2','x0*x9**2 - x5*x9','x8**2*x9**2']
for q in G0:extract(q,W0[q],False)
for q in G1:extract(q,W1[q],True)
# Sequentially the first four minors force x3=x1=0, x6=x8, x7=x9.
# The next six force x5=1, x9=-1, x4=0, x2=0, x0=-1, x8=0.
Vfull=[0,1,3,4,5,7];graph=[[-1,0],[0,0],[0,1],[0,0],[0,-1],[0,-1]]
T2={(i,j,k):T[f,j,k]-sum(graph[i][l]*T[q,j,k] for l,q in enumerate(first_drop)) for i,f in enumerate(Vfull) for j,k in product(range(8),repeat=2)}
Tpar=[{(i,j,k):-(i==3)*T[q,j,k] for i,j,k in T2} for q in first_drop]
assert tuple(f2['coords'])==tuple(range(6)) and f2['mode']==0
u,det,ops,*_=replay(T2,(6,8,8),list(range(6)),[],2,f2['pivots'],family=Tpar)
assert u==101 and u>10*math.comb(5,2)
w=dict(first_chart=first_drop,first_pivots=cnt,first_pivot_product=str(prod),first_residual_minor_equations={q:W0[q] for q in G0},
  reduced_residual_minor_equations={q:W1[q] for q in G1},fixed_graph=graph,parameterized_coordinate=4,
  size_second=u,second_pivot_product=str(det),second_other_ops=ops,final_rank=13,first_mode=m0)
Path(a.out).write_text(json.dumps(w,indent=2));print(w)
