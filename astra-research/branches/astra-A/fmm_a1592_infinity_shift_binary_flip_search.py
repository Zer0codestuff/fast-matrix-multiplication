"""Finite flip/plus walk for (C/L)+dLL over F2, 14 to 13."""
import itertools as it,json,time,random,collections as co
import sympy as sp
from pathlib import Path
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import marginal_pivots
def bit(v):return sum((int(x)%2)<<j for j,x in enumerate(v))
L=[1<<8]*3
D=[[0,1,-1,-1,0,0,0,1,0],[0,0,-1,1,1,1,0,0,0],[-1,1,0,0,1,0,1,0,0]]
D=list(map(bit,D))
def base(h):
 _,S=read('FMM-A1457-full-r153-core-variant-0.json');R=S[-14:]
 A=json.loads(Path('FMM-A1454-cyclic-seven-surgery-result.json').read_text());LL=dict(A['formula'][0][2]);P=marginal_pivots(tensor(R));U=[]
 for g in range(3):
    v=sp.Matrix([sp.Rational(LL.get(i,0))for i in P[g]])
    if g==2:v=-v
    k=next(k for k,u in enumerate(v)if u)
    G=sp.Matrix.hstack(*(sp.eye(9)[:,j]for j in range(9)if j!=k),v).inv()
    X=G*sp.Matrix(9,14,lambda i,j:sp.Rational(R[j][g].get(P[g][i],0)))
    U.append([bit(X[:8 if h==g else 9,i])for i in range(14)])
 V=L.copy();V[h]=D[h]
 return canon(list(zip(*U))+[tuple(V)])
def canon(U):
 a=set()
 for r in U:
    if not all(r):continue
    if r in a:a.remove(r)
    else:a.add(r)
 return tuple(sorted(a))
def loc(x):
 while x:
    y=x&-x;yield y.bit_length()-1;x^=y
def dy(a,b,n=9):return sum(b<<(n*i)for i in loc(a))
def tens(U):
 z=0
 for a,b,c in U:z^=dy(a,dy(b,c),81)
 return z
def dep(S,h):
 a,b=(h+1)%3,(h+2)%3;sub={}
 for j,F in enumerate(S):
    x=dy(F[a],F[b]);k=1<<j
    while x and x.bit_length()in sub:
      y,v=sub[x.bit_length()];x^=y;k^=v
    if not x:return k
    sub[x.bit_length()]=x,k
 return 0
def clean(S):
 while True:
    for h in range(3):
      k=dep(S,h)
      if not k:continue
      J=list(loc(k));i=J.pop();t=S[i][h];W=list(S)
      for j in J:
        a=list(W[j]);a[h]^=t;W[j]=tuple(a)
      S=canon(W[:i]+W[i+1:]);break
    else:return S
def moves(S,pl=False):
 for i,j in it.permutations(range(len(S)),2):
    F,K=S[i],S[j]
    for h in range(3):
      a,b=(h+1)%3,(h+2)%3
      if F[h]==K[h] and not pl:
        W=list(S);q=list(F);r=list(K);q[a]^=K[a];r[b]^=F[b]
        W[i]=tuple(q);W[j]=tuple(r)
        yield canon(W),(h,i,j,'flip')
      elif pl and all(F[g]!=K[g]for g in range(3)):
        W=list(S);q=list(F);r=list(K);s=list(F)
        q[b]^=K[b];r[h]^=F[h];s[a]^=K[a];s[b]=K[b]
        W[i]=tuple(q);W[j]=tuple(r);W.append(tuple(s))
        yield canon(W),(h,i,j,'plus')
def main():
 deadline=time.monotonic()+80;stats=[]
 for a in range(3):
    seed=base(a);target=tens(seed);assert len(seed)==14
    S=clean(seed);delays=[S];seen={S};par={S:None};Q=co.deque([S]);count=co.Counter();got=S if len(S)<=13 else None
    own=time.monotonic()+24;rr=random.Random(74100+a)
    stage=0
    while not got and time.monotonic()<min(own,deadline) and len(seen)<150000:
        if not Q:
           if stage!=0:break
           stage=1
           rr.shuffle(delays)
           for S0 in delays[:60]:
              M=list(moves(S0,True));rr.shuffle(M)
              for U,step in M[:30]:
                V=clean(U);assert tens(V)==target
                if V in seen:continue
                seen.add(V);par[V]=(S0,step);Q.append(V)
                if len(V)<=13:got=V;break
              if got:break
           continue
        S=Q.popleft();count[stage,len(S)]+=1
        for U,step in moves(S):
           V=clean(U)
           if V in seen:continue
           assert tens(V)==target
           seen.add(V);par[V]=(S,step);Q.append(V)
           if stage==0:delays.append(V)
           if len(V)<=13:got=V;break
    trace=[]
    if got:
       s=got
       while par[s]:
          s0,step=par[s];trace.append([step,list(s)]);s=s0
       trace=list(reversed(trace))
    print(a,len(seen),dict(count),'result',len(got)if got else None,flush=True)
    stats.append(dict(axis=a,visited=len(seen),counts=[[list(k),v]for k,v in count.items()],seed=list(seed),scheme=list(got)if got else None,trace=trace))
 with Path('FMM-A1592-infinity-shift-binary-flip-search-result.json').open('x')as file:json.dump(stats,file)
if __name__=='__main__':main()
