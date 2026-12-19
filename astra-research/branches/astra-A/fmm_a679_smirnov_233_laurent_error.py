"""Smirnov 2013, Table 4 (p. 1980): machine verification of coefficients and the residual."""
from collections import defaultdict, Counter
import itertools,json,sympy as s
from pathlib import Path
src='https://www.mathnet.ru/php/archive.phtml?jrnid=zvmmf&option_lang=eng&paperid=9955&wshow=paper'
T=[
("0 -1 1 -1 1 -x^-1 x -x^-1 x^-1","0 x^-1 x 0 0 0","0 x^-1 0 0 0 0"),
("x 0 -x^2 0 0 x^-1 x^-1 -1 -x^-1","0 x^-1 0 0 x^2 -1","x^-1 0 0 0 0 0"),
("-x^2 0 x^2 0 0 0 0 0 x^-1","-x^-1 0 0 0 1+x^2 0","x^-1 0 x 0 0 -x"),
("0 0 0 1 0 x^-1 -x -1 0","0 0 1 0 0 0","1 1 x 0 0 0"),
("0 0 x^2 0 0 0 0 0 x^-1","-x^-1 -x^-1 0 0 1 1","-x^-1 0 0 0 0 x"),
("0 0 0 0 0 -x^-1 0 1 0","0 -x^-1 -x 0 -x^2 1","-x^-1 0 0 0 1 0"),
("x 0 0 0 0 0 x^-1 0 0","0 -x^-1 x^3 0 0 1","x^-1 0 0 x 0 0"),
("0 0 0 1 -1 x^-1 -x 0 0","0 -x^-1 0 0 0 0","0 -x^-1 0 x^-1 0 0"),
("0 0 0 0 0 -x^-1 0 0 0","0 x^-1 x -1 x^2 -1","0 0 0 0 1 0"),
("0 x^2 1 0 0 0 0 0 x^-1","x^-1 0 0 0 0 0","0 x^-1 x 0 0 -x"),
("0 0 1 0 0 0 0 0 x^-1","x^-1 x^-1 x 0 0 0","0 -x^-1 0 0 0 x"),
("x^2+x^3 0 0 1 -1 x^-1 0 0 0","0 x^-1 0 x 0 0","0 0 0 x^-1 0 0"),
("0 1 0 0 0 0 0 x^-1 0","0 x^-1 x+x^2 0 x^2 0","0 x^-1 0 0 x 0"),
("0 0 0 0 -1 x^-1 0 0 0","0 0 0 1 0 0","0 0 0 -1 -1 x"),
]
x=s.Symbol('x')
def conv(v):
 return [(int(e.as_powers_dict().get(x,0)),int(e.as_coeff_mul(x)[0])) for e in s.Add.make_args(s.sympify(v.replace('^','**'))) if e]
def format(G,A,B):
 aa=A.split();bb=B.split();cc=G.split();assert [len(aa),len(bb),len(cc)]==[6,6,9]
 return [[conv(x)for x in y]for y in [aa,cc,[bb[3*k+j]for j in range(3)for k in range(2)]]]
S=[format(*p) for p in T]
R=defaultdict(Counter)
for u,v,w in S:
 for i,j,k in itertools.product(range(6),range(9),range(6)):
  for (a,A),(b,B),(c,C)in itertools.product(u[i],v[j],w[k]):
   R[a+b+c][i,j,k]+=A*B*C
Z={d:{p:q for p,q in E.items()if q}for d,E in R.items() if any(E.values())}
E={(2*i+k,3*i+j,2*j+k):1 for i,j,k in itertools.product(range(3),range(3),range(2))}
assert Z[0]==E and not any(k<0 for k in Z)
def flat(Q):
 ans=[]
 for a in range(3):
  b,c=[i for i in range(3)if i!=a];D=[6,9,6];M=s.zeros(D[a],D[b]*D[c])
  for t,v in Q.items():M[t[a],D[c]*t[b]+t[c]]=v
  ans.append(M.rank())
 return ans
for d,F in sorted(Z.items()): print('DEGREE',d,len(F),flat(F),flush=True)
for t in [-2,-1,1,2]:
 E=Counter()
 for d,F in Z.items():
  if d:
   for q,v in F.items():E[q]+=v*t**d
 E={q:v for q,v in E.items()if v}
 print('EVAL',t,len(E),flat(E))
with open('FMM-A679-Smirnov-233-table4-Laurent-error-EXACT.json','x')as f:
 json.dump(dict(source=src,source_page=1980,terms=S,by_power={d:[[*k,v]for k,v in sorted(F.items())]for d,F in Z.items()}),f,indent=2);f.write('\n')
