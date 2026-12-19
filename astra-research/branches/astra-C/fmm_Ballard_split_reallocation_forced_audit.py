"""Independent exact proof for T1 plus column 11: force a line, then delete a second term."""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction
from sympy import Matrix
from fmm_ballard_standard_cyclic_two_fixed import seed
import argparse, json, math
P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
f0=json.loads(Path('C-FMM-203-Ballard-reallocation-11-residual-full.json').read_text())
f1=next(f for f in json.loads(Path('C-FMM-204-Ballard-reallocation-11-secondchart.json').read_text()) if 'certificate'in f)
F,U=seed();terms=[[x.tolist()]*3 for x in F]
for uu in (U[:3],U[3:]):
    for w in range(3):
        for v in uu:
            terms.append([v[(j-w)%3].tolist() for j in range(3)])
n=12;m0=2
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
def replay(T,N,V,K,p,cert):
    d=len(V);k=len(K);b=N[1];c=N[2];Z=(0,)*(k*d)
    I=list(combinations(range(d),p))
    J=list(combinations(range(d),p+1));dims=(c*len(J),b*len(I))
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
first_keep=[0,1,3,4,5,6,7];first_drop=[2]
cnt,prod,free,A,C,Z=replay(T,N,first_keep,first_drop,3,f0['constant_certificate'])
assert cnt==199 and not free
targets=[]
for j in range(7):
    it=(0,)*j+(1,)+(0,)*(6-j)
    sq=(0,)*j+(2,)+(0,)*(6-j)
    targets.append({sq:1} if j!=2 else {sq:1,it:-2,Z:1})
covered={}
for r,s in combinations([i for i,R in enumerate(A) if R],2):
    for i,j in combinations(sorted(set(A[r])|set(A[s])),2):
        N0=add({},A[r].get(i,{}),A[s].get(j,{}))
        N0=diff(N0,A[r].get(j,{}),A[s].get(i,{}))
        if not N0:continue
        q=N0[max(N0)]
        p0={e:c/q for e,c in N0.items()}
        for k,g in enumerate(targets):
            if g==p0 and k not in covered:covered[k]=[r,s,i,j,str(q)]
assert len(covered)==7
L0=Matrix.eye(8)[first_keep,:]-Matrix(f1['augmented_first_line'])*Matrix.eye(8)[first_drop,:]
assert f1['augmented_first_line']==[0,0,1,0,0,0,0]
V1=[L0*V[0],V[1],V[2]]
assert f1['mode']==0
V2=[Matrix(D)*W for D,W in zip(f1['projections'],V1)]
T2,N2=tensor(V2);concise(T2,N2)
u,det,ops,*_=replay(T2,N2,f1['V'],f1['K'],f1['p'],f1['certificate'])
assert u==55 and u>(10-1)*math.comb(4,2)
w=dict(first_chart=first_drop,first_pivots=cnt,first_pivot_product=str(prod),first_residual_square_minors=covered,
 size_second=u,second_chart=f1['K'],second_keep=f1['V'],second_pivot_product=str(det),second_other_ops=ops,
 final_rank=12,first_mode=m0)
Path(a.out).write_text(json.dumps(w,indent=2));print(w)
