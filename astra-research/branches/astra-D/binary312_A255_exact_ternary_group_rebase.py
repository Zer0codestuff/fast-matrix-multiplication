"""Exact projective ternary bases for groups with one unchanged common factor."""
from pathlib import Path
from itertools import product,combinations
from collections import defaultdict,Counter
from argparse import ArgumentParser
from functools import lru_cache
import sys,json
import sympy as sp
from verify_tensor import read,check

def normalize(x):
 t=next(c for c in x if c);return tuple(t*c for c in x),t
def support(x):return sum(bool(c)for c in x)
def mat_cols(M):return [tuple(int(q) for q in r)for r in M.T.tolist()]

def choices(T,I,h,opt):
 a,b=(h+1)%3,(h+2)%3;n=len(I)
 U=sp.Matrix.hstack(*(sp.Matrix(T[i][a])for i in I));V=sp.Matrix.hstack(*(sp.Matrix(T[i][b])*normalize(T[i][h])[1]for i in I))
 s=tuple(U.T.rref()[1]);t=tuple(V.T.rref()[1]);assert len(s)==n and len(t)==n,(I,h,len(s),len(t))
 H=U.extract(s,range(n)).inv()
 # Any exact same m-term factorization is related by a GL_m(Q) basis change.
 # Selecting a ternary sign representative on m physical pivot rows enumerates every possible first factor.
 E=[]
 for coef in product((-1,0,1),repeat=n):
    if not any(coef):continue
    q=H*sp.Matrix(coef);v=U*q
    if next(c for c in v if c)<0:continue
    if any(c not in (-1,0,1)for c in v):continue
    E.append((support(v),q,tuple(int(c)for c in v)))
 E.sort(key=lambda t:(t[0],t[2]));total=0
 base=sum(support(T[i][a])+support(T[i][b])for i in I);bound=base;best=[]
 for K in combinations(range(len(E)),n):
    total+=1
    if total>opt.capcomb:break
    P=[E[i]for i in K];f=sum(q[0]for q in P)
    if f+n>=bound:continue
    L=sp.Matrix.hstack(*(q[1]for q in P))
    if not L.det():continue
    W=V*L.inv().T
    if any(c not in (-1,0,1)for c in W):continue
    v=support(W)
    if f+v>=bound:continue
    bound=f+v;best=P,mat_cols(W),L
 Q=dict(axis=h,slots=I,candidate_vectors=len(E),tested_columns=total,exhaustive=total<=opt.capcomb,base=base,optimal_in_scanned=bound,savings=base-bound)
 if best:
    P,W,L=best;H0=normalize(T[I[0]][h])[0];J=[]
    for i,(_,q,U0),V0 in zip(I,P,W,strict=True):
       sign=normalize(T[i][h])[1]; E=[(),(),()];E[a]=U0;E[b]=tuple(sign*v for v in V0);E[h]=T[i][h];J.append(E)
    assert sp.Matrix.hstack(*(sp.Matrix(x[a])for x in J))*sp.Matrix.hstack(*(normalize(x[h])[1]*sp.Matrix(x[b])for x in J)).T==U*V.T
    Q['replacement']=J;Q['basis_transform']=[[str(x)for x in row]for row in L.tolist()]
 return Q

def pack(P):
 C=[sum(1<<j for j in q['slots'])for q in P]
 F=[sum(1<<j for j,c in enumerate(C)if b&c)for b in C]
 def S(x):
   while x:j=x&-x;yield j.bit_length()-1;x^=j
 @lru_cache(maxsize=None)
 def dfs(P0):
   if not P0:return 0,()
   T=defaultdict(list)
   for i in S(P0):
    for j in P[i]['slots']:T[j].append(i)
   V=max(T.values(),key=len);win,src=dfs(P0&~sum(1<<i for i in V))
   for j in V:
    w,u=dfs(P0&~F[j]);w+=P[j]['savings']
    if w>win:win,src=w,(j,*u)
   return win,src
 return dfs((1<<len(C))-1)

def run(opt):
 A=json.loads(opt.source.read_text());T=[list(u)for u in zip(*(A[k]for k in 'uvw'),strict=True)]
 History=[];before=None
 for stage in range(opt.rounds):
    P=[]
    for h in range(3):
       if opt.fixedW and h!=2:continue
       G=defaultdict(list)
       for i,r in enumerate(T):G[normalize(r[h])[0]].append(i)
       print('stage',stage,'axis',h,'group sizes',dict(Counter(len(i)for i in G.values())),flush=True)
       for I in G.values():
          if not 2<=len(I)<=opt.maxm:continue
          q=choices(T,I,h,opt);P.append(q)
          if q['savings']:print({k:v for k,v in q.items()if k not in ('replacement','basis_transform')},flush=True)
    records=[u for u in P if u['savings']]
    gain,S=pack(records)
    for i in S:
       q=records[i]
       for j,r in zip(q['slots'],q['replacement'],strict=True):T[j]=r
    History.append(dict(stage=stage,gain=gain,candidates=P,applied=[records[i]for i in S]))
    if not gain:break
 stamped={k:list(t)for k,t in zip('uvw',zip(*T,strict=True),strict=True)};stamped.update(n=A['n'],m=A['m'])
 saved=opt.output.with_name(opt.output.stem+'_scheme.json');saved.write_text(json.dumps(stamped,separators=(',',':'))+'\n')
 shape,terms,_,_,sha=read(saved);z=check(shape,terms,'ZT')
 assert z['active_products']==313 and z['violations']==0
 O=dict(sha=sha,verification=z,artifact=saved.name,rounds=History)
 opt.output.write_text(json.dumps(O,indent=2)+'\n');print({k:v for k,v in O.items()if k!='rounds'},flush=True)
if __name__=='__main__':
 P=ArgumentParser();P.add_argument('source',type=Path);P.add_argument('output',type=Path);P.add_argument('--fixedW',action='store_true');P.add_argument('--maxm',type=int,default=5);P.add_argument('--rounds',type=int,default=4);P.add_argument('--capcomb',type=int,default=200000);run(P.parse_args())
