#!/usr/bin/env python3
"""Finite relaxed two-three-point-class incidence replay for q=2, k=6.
Allows arbitrary independent pair-slot matchings per leaf and relaxes inner output gauges.
Never infers existence from survival."""
from strassen_nested_seed49 import *
from itertools import permutations
import argparse

def reduce(W,x):
    for i in range(len(W)-1,-1,-1):
        if x>>i&1:x^=W[i]
    return x

def add(W,x):
    x=reduce(W,x)
    if not x:return W
    j=x.bit_length()-1
    return W[:j]+(x,)+W[j+1:]

def canon(l):
    return min(tuple(sum(1<<(2*(p[v-1]-1)) for v in x) for x in l) for p in permutations((1,2,3)))
def dec(l):return tuple(j for j in (1,2,3) for _ in range((l>>(2*(j-1)))&3))

def rank3(m):
    K=set()
    for tr in (False,True):
      a,b=(m+1)%3,(m+2)%3
      if tr:a,b=b,a
      P=[(bitcode(t[a]),bitcode(t[b])) for t in F0];mat=lambda x,y:sum(y<<(4*k) for k in bits(x))
      D={xor_words(mat(*P[i]) for i in bits(u)):u for u in range(128)};assert len(D)==128
      for R,S in permutations(range(1,16),2):
       j0=next((i for i,(x,y) in enumerate(P) if y==R),None)
       if j0 is None:continue
       L=[(u,v) for u,v in product(range(16),repeat=2) if mat(u,R)^mat(v,S) in D]
       J=len(system_cols(u for u,v in L))
       if J!=3:continue
       assert len(L)==8
       sup=0
       for u,v in L:sup|=D[mat(u,R)^mat(v,S)]
       Q=[[2] if sup>>i&1 else [] for i in range(7)]
       if Q[j0]:Q[j0]=[3]
       else:Q[j0]=[1]
       K.add(canon(Q))
    return K

def relaxed_one_leaf():
    # Deliberately allow every count of each of the 3 patterns, total <=7.
    # Unlike C++ small profiles, the dynamic format uses tuples to allow >3 repeated occurrences.
    L=set()
    for j in range(7):
      for a,b,c in combinations_with_replacement(range(8),3):
       if a+b+c>7 or not c:continue
       Q=[()] * 7;Q[j]=(1,)*a+(2,)*b+(3,)*c;L.add(tuple(Q))
    return L

@lru_cache(maxsize=4096)
def opts(A,B):
    # Every partial matching of physical native axes between the two supports is allowed.
    # At most seven total old native axes in a leaf; each chosen set is distinct in coefficient rows.
    M=set()
    a,b=len(A),len(B)
    for k in range(min(a,b)+1):
      if a+b-k>7:continue
      for I in combinations(range(a),k):
       for J in permutations(range(b),k):
        X={A[i]|(B[j]<<2) for i,j in zip(I,J)}
        X.update(A[i] for i in range(a) if i not in I)
        X.update(B[j]<<2 for j in range(b) if j not in J)
        m=sum(1<<x for x in X);M.add(m)
    V=set()
    for m in M:
      x=m
      while x:
        V.add(x);x=(x-1)&m
    return tuple(sorted(V,key=lambda x:(-x.bit_count(),x)))

def assess(P,Q,eq,rep,exact):
    W=[]
    for j,(A,B) in enumerate(zip(P,Q)):
      X=opts(A,B)
      if not X:continue
      if len(X)==1 and not X[0]:continue
      W.append((j,X))
    W.sort(key=lambda t:(-max(x.bit_count() for x in t[1]),len(t[1]),t[0]))
    K=len(W);U=[0]*(K+1)
    for i in range(K-1,-1,-1):
        U[i]=U[i+1]
        for v in W[i][1]:U[i]|=v
    if U[0].bit_count()<7:return False,0
    Z=(0,)*16;calls=0
    def rec(k,V,S,old):
      nonlocal calls;calls+=1
      n=V.bit_count()
      if n>=7:return tuple(old)
      if k==K or (V|U[k]).bit_count()<7:return False
      j,L=W[k]
      for x in L:
        if x&V or (x|V|U[k+1]).bit_count()<7:continue
        for y in bits(x):
         if y==0:raise AssertionError
        G=[(y,j) for y in bits(x)]
        A=S
        if exact:
          for y,r in G:
              for w in eq[y][r]:A=add(A,w)
          C=set();ok=True
          for y,r in (*old,*G):
             z=reduce(A,rep[y][r]);t=(z,r)
             if not z or t in C:ok=False;break
             C.add(t)
          if not ok:continue
        res=rec(k+1,V|x,A,[*old,*G])
        if res:return res
      return False
    return rec(0,0,Z,[]),calls

def main(args):
    from itertools import combinations_with_replacement
    globals()['combinations_with_replacement']=combinations_with_replacement
    m=args.mode;in0=H/f'strassen_nested_universal_quota2_pair_m{m}.log'
    A={tuple(tuple(dec(v)) for v in map(int,l.split()[1:])) for l in in0.read_text().splitlines() if l.startswith('pairprofile ')}
    B={tuple(tuple(dec(v)) for v in p) for p in rank3(m)}
    C=relaxed_one_leaf()
    X=sorted(A|B|C);ct=Counter();Y=Counter();first=[]
    print(m,'profiles',len(A),len(B),len(C),'union',len(X),flush=True)
    F=[bitcode(t[m]) for t in F0]
    eq=[[[sum(y<<(4*k) for k in bits(z)) for z in range(1,16) if not (z&v).bit_count()%2] for v in F] for y in range(16)]
    rep=[[y<<(4*((v&-v).bit_length()-1)) for v in F] for y in range(16)]
    for i,p in enumerate(X):
      for q in X[:i+1]:
        def ty(p):return 'low' if p in A else 'rank3' if p in B else 'relaxed-native'
        r=(min(ty(p),ty(q)),max(ty(p),ty(q)));ct['profile-pairs']+=1
        f,t=assess(p,q,eq,rep,not args.coarse);ct['nodes']+=t
        if f:
           Y[r]+=1
           if len(first)<40:first.append({'profiles':[p,q],'selected_rows':f,'category':r})
    U={'mode':m,'counts':ct,'survivors':list(Y.items()),'first_examples':first}
    print(U['counts'],U['survivors'],flush=True)
    (H/f'strassen_nested_quota2_three_three_m{m}{"_coarse" if args.coarse else ""}.json').write_text(json.dumps(U,separators=(',',':'))+chr(10))
if __name__=='__main__':
 a=argparse.ArgumentParser();a.add_argument('--mode',type=int,default=0);a.add_argument('--coarse',action='store_true');main(a.parse_args())
