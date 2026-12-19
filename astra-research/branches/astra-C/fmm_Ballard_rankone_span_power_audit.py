"""Recompute rank-one-locus exclusion certificates as polynomial identities."""
from pathlib import Path
from itertools import product
from sympy import Matrix,Poly,Rational,symbols,zeros
from fmm_ballard_standard_cyclic_two_fixed import seed
import argparse, json,math
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--seedfile');P.add_argument('--source',required=True);P.add_argument('--koszul',required=True)
a=P.parse_args()
F,U=seed();terms=[[x.tolist()]*3 for x in F]
for uu in (U[:3],U[3:]):
    for w in range(3):
        for v in uu:
            terms.append([v[(j-w)%3].tolist() for j in range(3)])
if a.seedfile:
    S=[list(map(int,l.split())) for l in Path(a.seedfile).read_text().splitlines()]
    terms=[[q[1:],S[S[q[0]][0]][1:],S[q[0]][1:]] for q in S]
records=json.loads(Path(a.source).read_text());Z=[]
expected={tuple(r['ids']):r['goal'] for r in json.loads(Path(a.koszul).read_text())['survivors']}
for r in records:
 ids=r['ids'];m=r['mode'];goal=expected.pop(tuple(ids))
 W=[]
 for j in range(3):
    V=Matrix([terms[t][(m+j)%3] for t in ids]).T
    pos=list(V.T.rref()[1]);W.append(V[pos,:])
 b,c=W[1].rows,W[2].rows
 assert W[0].rows==goal
 x=symbols('a:'+str(goal))
 M=Matrix([[sum(sum(u*x[k] for k,u in enumerate(W[0].col(t)))*W[1][i,t]*W[2][j,t] for t in range(len(ids))) for j in range(c)] for i in range(b)])
 C=Matrix([list(M.diff(v)) for v in x])
 assert C.rank()==goal
 L=sum(Rational(a)*v for a,v in zip(r['linear'],x))
 assert L!=0
 S=0
 for h in r['certificate']:
    i,j,k,l=h['minor'];u=Rational(h['coeff'])*(M[i,k]*M[j,l]-M[i,l]*M[j,k])
    u*=math.prod(t**e for t,e in zip(x,h['monomial']))
    S+=u
 assert Poly(L**r['power']-S,*x,domain='QQ').is_zero
 Z.append(dict(ids=ids,mode=m,dim_slice=goal,power=r['power'],num_minor_terms=len(r['certificate']),functional=str(L)))
assert not expected
Path(a.out).write_text(json.dumps(Z,indent=2))
print('verified',len(Z),'degrees',sorted(set(r['power'] for r in Z)),'max terms',max(r['num_minor_terms'] for r in Z))
