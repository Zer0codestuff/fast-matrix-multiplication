"""Enumerate every achievable one-large-block mask in a rank-seven outer gauge."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
from collections import Counter
import json
from sympy import Matrix
from verify_E33_rank48_seed_and_color_fusion import parse
p=Path(__file__).resolve().parent
def source():
 J=json.load(open(p.parents[2]/'.local/ref/renew/solven.json'))['schemes'];Q=next(q for q in J if q.get('format')==[2,2,2] and q.get('source')=='Strassen 1969')
 T=[]
 for s in Q['multiplications']:
    _,e=s.split('=',1);aa,bb=e.split(')*(');T.append([parse(aa.strip()[1:],'a'),parse(bb.strip()[:-1],'b'),{}])
 for s in Q['elements']:
    n,e=s.split('=',1);i,j=map(int,n.strip()[1:]);Z=parse(e,'m')
    for u,v in Z.items():T[int(u[1:])-1][2]['c'+str(j)+str(i)]=v
 return [[Matrix([[M.get(f'{q}{i}{j}',0) for j in (1,2)] for i in (1,2)]) for M,q in zip(V,'abc')]for V in T]
def per_axis(T,k):
    A=[X[k] for X in T];C=[X[(k+2)%3] for X in T];N=[]
    for j in (0,1):
      H=[]
      for X in (A if j==0 else C):
        for v in (X.T if j==0 else X).nullspace():H.append(tuple(v))
      H.extend((1,b) for b in range(-20,21));H.append((0,1));N.append(list(dict.fromkeys(H)))
    O={}
    for al,v in product(*N):
      a=Matrix([al]);b=Matrix(v);u=(a*b)[0]
      if not u:continue
      S=0
      for i,(X,Y) in enumerate(zip(A,C)):
        if not any(a*X) or not any(Y*b):S|=1<<i
      if S in O:continue
      W=Matrix.hstack(b,a.nullspace()[0]);assert W.det(); assert all(not any(W.inv()[0,:]* X)==(not any(a*X)) for X in A)
      O[S]=W
    V=[]
    for u in sorted(O,key=lambda x:-x.bit_count()):
      if not any((u|v)==v for v,U in V):V.append((u,O[u]))
    return V
def run():
    T=source();J=[per_axis(T,k) for k in range(3)];D=[[(u,[[str(x) for x in q] for q in M.tolist()]) for u,M in W] for W in J]
    print('axes',[(len(q),Counter(m.bit_count() for m,U in q)) for q in J],flush=True)
    (p/'E47-strassen-gauge-masks.json').write_text(json.dumps(D,indent=2)+'\n')
if __name__=='__main__':run()
