#!/usr/bin/env python3
'''Complete literal rigid rank-three kernel-plane retraction census of exact 336/40.'''
from pathlib import Path
from itertools import product
from collections import Counter, defaultdict
import json
from flint import fmpq as Q,fmpq_mat as M
from fmm_a2136_6612_odd_and_rational_parse import data8,check
from fmm_a1956_four_anchor_independent_replay import rows,null,dot


def basis(T):
 R,s=M([list(t)for t in T]).rref();return tuple(tuple(R[i,j]for j in range(R.ncols()))for i in range(s))

def flat(T):return [z for r in rows(T)for z in r]

def p_restrict(F,E,K):
 e=tuple(zip(*E));k=tuple(zip(*K));X=M([list(a)+list(b)for a,b in zip(e,k)])
 if not X.det():return None
 E0=M([list(a)for a in e]);L=M(rows(X.inv())[:3]);assert L*E0==M([[int(i==j)for j in range(3)]for i in range(3)])
 out=[]
 for U,V,W in F:
    B=flat(M([V[6*i:6*(i+1)]for i in range(3)])*E0);C=flat(M([W[6*i:6*(i+1)]for i in range(3)])*L.transpose())
    if any(B)and any(C):out.append([list(map(Q,U)),B,C]);
 return out

def compress(T,h):
 a,b=(h+1)%3,(h+2)%3;W=M([[x*y for x in t[a]for y in t[b]]for t in T]).transpose();E,s=W.rref()
 piv=[next(j for j in range(len(T))if E[i,j])for i in range(s)];W0=M(rows(E)[:s])*M([t[h]for t in T]);
 R=[]
 for j,i in enumerate(piv):
    f=[t.copy()for t in T[i]];f[h]=rows(W0)[j]
    if any(f[h]):R.append(f)
 return R

def main():
 src='FMM-A2135-Lille-336-40-LRP.bz2';F,o,sha=data8(src,(3,3,6));r=[[],[]]
 for U,V,W in F:
    V=[V[6*i:6*(i+1)]for i in range(3)];W=[W[6*i:6*(i+1)]for i in range(3)]
    r[0].append(basis(null(V,6)));r[1].append(basis(W));assert len(r[0][-1])==len(r[1][-1])==3
 C=[defaultdict(set),defaultdict(set)]
 for i in range(2):
    for j,x in enumerate(r[i]):C[i][x].add(j)
 A=[];best=999;table=Counter();order=[]
 for E,K in product(*C):
    T=p_restrict(F,E,K)
    if T is None:continue
    raw=len(T);assert raw==40-len(C[0][E]|C[1][K]);table[raw]+=1;order.append((raw,E,K,T))
 print('physical planes',len(C[0]),len(C[1]),'raw histogram',sorted(table.items()),flush=True)
 for raw,E,K,T in sorted(order,key=lambda z:z[0]):
    for i in range(3):
       V=compress(T,i)
       if len(V)<len(T):T=V
    nr=len(T);A.append(dict(raw=raw,final=nr,E=[[str(w)for w in x]for x in E],K=[[str(w)for w in x]for x in K]))
    assert check(T,(3,3,3),64)
    if nr<best:
       best=nr;print('verified',nr,'raw',raw,flush=True)
       with Path(f'FMM-A2138-336-to-333-r{nr}-verified-Q.json').open('x')as file:json.dump(dict(source=src,sha=sha,terms=[[[str(x/(64 if i==2 else 1))for x in v]for i,v in enumerate(t)]for t in T],coefficient_orientation='W ordinary',products=nr,planes=A[-1]),file,separators=(',',':'))
 Path('FMM-A2138-336-to-333-planes-result.json').write_text(json.dumps(dict(source=src,sha=sha,planes=[len(x)for x in C],raw_hist=sorted(table.items()),best=best,rows=A),indent=2)+'\n')
if __name__=='__main__':main()
