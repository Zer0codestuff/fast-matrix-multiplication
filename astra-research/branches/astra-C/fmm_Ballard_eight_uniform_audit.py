"""Reassemble exact minors independently of the reallocation scout."""
from itertools import product,combinations
from fractions import Fraction
from pathlib import Path
from sympy import Matrix
from fmm_ballard_standard_cyclic_two_fixed import seed
import argparse,json,math
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--seedfile');P.add_argument('--source',default='C-FMM-199-Ballard-reallocation-uniform-substitution.json')
a=P.parse_args()
raw=json.loads(Path(a.source).read_text());F,U=seed()
terms=[[x.tolist()]*3 for x in F]
for uu in (U[:3],U[3:]):
    for w in range(3):
        for v in uu:
            terms.append([v[(j-w)%3].tolist() for j in range(3)])
if a.seedfile:
    S=[list(map(int,l.split())) for l in Path(a.seedfile).read_text().splitlines()]
    terms=[[q[1:],S[S[q[0]][0]][1:],S[q[0]][1:]] for q in S]
assert len(terms)==23
Y={}
for f,RR in raw.items():
 i=int(f)
 for H in RR:
    if 'certificate' not in H:continue
    D=[Matrix(Q) for Q in H['bases']]
    m=H['mode'];d=len(H['V']);K=H['K'];V=H['V'];k=len(K);p=H['p']
    indices=list(H['ids'])
    rec=H['certificate']; h=len(rec)
    assert h>math.comb(d-1,p)*(len(indices)-1-k) and set(K).isdisjoint(V)
    W=[]
    for j in range(3):
        E=Matrix([terms[t][(j+m)%3] for t in indices]).T
        positions=D[j].T.rref()[1];Q=D[j][list(positions),:].inv()*E[list(positions),:]
        assert D[j]*Q==E
        denom=math.lcm(*[int(v.q) for v in Q]);W.append([[int(u*denom) for u in row] for row in Q.tolist()])
    dims=[len(u) for u in W];_,b,c=dims
    T={(l,q,r):sum(a0*a1*a2 for a0,a1,a2 in zip(W[0][l],W[1][q],W[2][r])) for l,q,r in product(*(range(v) for v in dims))}
    for j in range(3):
        dims0=dims[:j]+dims[j+1:]
        assert Matrix([[T[tuple(list(v[:j])+[u]+list(v[j:]))] for v in product(*(range(x) for x in dims0))] for u in range(dims[j])]).rank()==dims[j]
    I=list(combinations(range(d),p))
    J=list(combinations(range(d),p+1));Z=(0,)*(k*d)
    ri={r:n for n,(r,s,v) in enumerate(rec)};ci={s:n for n,(r,s,v) in enumerate(rec)}
    assert len(ri)==len(ci)==h
    A=[{} for _ in ri];C=[set() for _ in ci]
    for r,R in ri.items():
      ss,ccc=divmod(r,c)
      cof=set(J[ss])
      for s,S in ci.items():
        tt,bbb=divmod(s,b)
        w0=set(I[tt])
        if not w0.issubset(cof):continue
        l=(cof-w0).pop();sign=(-1)**len(w0&set(range(l)))
        q={}
        if z:=T[V[l],bbb,ccc]*sign:q[Z]=Fraction(z)
        for jj,e in enumerate(K):
            if z:=-T[e,bbb,ccc]*sign:
                y=(0,)*(l*k+jj)+(1,)+(0,)*(k*d-l*k-jj-1)
                q[y]=Fraction(z)
        if q:A[R][S]=q;C[S].add(R)
    coef=Fraction(1)
    for z,(_,_,v) in enumerate(rec):
      v=Fraction(v)
      assert A[z][z]=={Z:v},(i,z,A[z][z],v)
      coef*=v
      bot=C[z]-{z};top=set(A[z])-{z}
      for r in bot:
        w=A[r].pop(z)
        for s in top:
            prev=A[r].get(s,{})
            g=prev.copy()
            for alpha,x in w.items():
                for beta,y in A[z][s].items():
                    f0=tuple(t+u for t,u in zip(alpha,beta));val=g.get(f0,0)-x*y/v
                    if val:g[f0]=val
                    else:g.pop(f0,None)
            if g:A[r][s]=g;C[s].add(r)
            elif prev:del A[r][s];C[s].remove(r)
      for s in top:C[s].remove(z)
      A[z]={};C[z]=set()
    Y[f]=dict(ids=indices,dims=dims,mode=m,charts=[K,V],size=h,constant_minor=str(coef),rank=len(indices),
              row_indices=list(ri),column_indices=list(ci))
    print({k:v for k,v in Y[f].items() if not k.endswith('indices')},flush=True)
Path(a.out).write_text(json.dumps(Y,separators=(',',':'),default=str))
