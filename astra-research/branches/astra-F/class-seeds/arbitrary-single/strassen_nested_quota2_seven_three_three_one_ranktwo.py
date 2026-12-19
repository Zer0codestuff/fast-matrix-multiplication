#!/usr/bin/env python3
"""Conservative incidence/output check of the k7 quotient-two 3/3/1 branch."""
from strassen_nested_quota2_three_three import *
from itertools import permutations,combinations_with_replacement
import argparse
import strassen_nested_quota2_three_three as q6
q6.combinations_with_replacement=combinations_with_replacement

@lru_cache(maxsize=16384)
def local(A,B):
 c=len(A);d=len(B);H=set()
 for k in range(min(c,d)+1):
  if c+d-k>7:continue
  for L in combinations(range(c),k):
   for M in permutations(range(d),k):
    p=Counter(A[i]|(B[j]<<2) for i,j in zip(L,M));p.update(A[i] for i in range(c) if i not in L);p.update(B[j]<<2 for j in range(d) if j not in M);p[0]=7-c-d+k
    H.add(tuple(sorted((r,min(t,2)) for r,t in p.items() if t)))
 S=set()
 for X in H:
  W={0}
  for v,k in X:
    Y=[0,1<<(v+16)]
    if v:
      Y.append(1<<v)
      if k>=2:Y.append((1<<v)|(1<<(v+16)))
    W={x|y for x in W for y in Y}
  S.update(W)
 return tuple(sorted(S,key=lambda x:(-x.bit_count(),x)))

def assess(P,Q,eq,rep):
    W=[]
    for j,(A,B) in enumerate(zip(P,Q)):
      X=local(A,B)
      if not X:return False,0
      if len(X)==1 and not X[0]:continue
      W.append((j,X))
    W.sort(key=lambda t:(-max(x.bit_count() for x in t[1]),len(t[1]),t[0]))
    K=len(W);U=[0]*(K+1)
    for i in range(K-1,-1,-1):
        U[i]=U[i+1]
        for v in W[i][1]:U[i]|=v
    if U[0].bit_count()<8:return False,0
    Z=(0,)*20;calls=0
    def rec(k,V,S,old):
      nonlocal calls;calls+=1
      n=V.bit_count()
      if n>=8:return tuple(old)
      if k==K or (V|U[k]).bit_count()<8:return False
      j,L=W[k]
      for x in L:
        if x&V or (x|V|U[k+1]).bit_count()<8:continue
        G=[(y,j) for y in bits(x)]
        A=S
        for y,r in G:
             assert y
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

def exact_inner_profiles(m):
    a,b=(m+1)%3,(m+2)%3;P=[(bitcode(t[a]),bitcode(t[b])) for t in F0];mat=lambda x,y:sum(y<<(4*k) for k in bits(x))
    B={}
    for i,(x,y) in enumerate(P):
        u=1<<i;z=mat(x,y)
        while z:
            h=z.bit_length()-1
            if h not in B:B[h]=(z,u);break
            v,w=B[h];z^=v;u^=w
        assert z
    Q=defaultdict(list)
    for x,y in product(range(1,16),repeat=2):
       z=mat(x,y);u=0
       for h in sorted(B,reverse=True):
           if z>>h&1:v,w=B[h];z^=v;u^=w
       if z:Q[z].append((x,y,u))
    shapes=set();count=0
    for V in Q.values():
      for L in combinations(V,3):
       if len({u for u,v,w in L})!=3 or len({v for u,v,w in L})!=3:continue
       count+=1
       a=L[0][2]^L[1][2];b=L[0][2]^L[2][2]
       S=[((a>>j)&1)|(((b>>j)&1)<<1) for j in bits(a|b)]
       shapes.add(min(tuple(sorted(p[v-1] for v in S)) for p in permutations((1,2,3))))
    out=set()
    for e in range(7):
     for S in shapes:
      Q=[()]*7;Q[e]=S;out.add(tuple(Q))
    print(m,'exact relaxed-native',count,sorted(shapes),flush=True)
    return out

def main(args):
    m=args.mode;in0=H/f'strassen_nested_universal_quota2_pair_ranktwo_m{m}.log'
    A={tuple(tuple(dec(v)) for v in map(int,l.split()[1:])) for l in in0.read_text().splitlines() if l.startswith('ranktwo-pairprofile ')}
    B=set()
    C=exact_inner_profiles(m)
    X=sorted(A|B|C);ct=Counter();Y=Counter();first=[]
    print(m,'profiles',len(A),len(B),len(C),'union',len(X),flush=True)
    F=[bitcode(t[m]) for t in F0]
    eq=[[[sum(y<<(5*k) for k in bits(z)) for z in range(1,16) if not (z&v).bit_count()%2] for v in F] for y in range(32)]
    rep=[[y<<(5*((v&-v).bit_length()-1)) for v in F] for y in range(32)]
    for i,p in enumerate(X):
      if i and i%50==0:print('progress',i,dict(ct),dict(Y),flush=True)
      for q in X[:i+1]:
        def ty(p):return 'low' if p in A else 'rank3' if p in B else 'relaxed-native'
        r=(min(ty(p),ty(q)),max(ty(p),ty(q)));ct['profile-pairs']+=1
        if p in C and q in C:
          # Both 3-point classes relaxed -> singleton also relaxed -> all same leaf -> impossible.
          ct['all-relaxed-eliminated']+=1;continue
        f,t=assess(p,q,eq,rep);ct['nodes']+=t
        if f:
           Y[r]+=1
           if len(first)<200:first.append({'profiles':[p,q],'selected_rows':f,'category':r})
    U={'mode':m,'counts':ct,'survivors':list(Y.items()),'first_examples':first}
    print(U['counts'],U['survivors'],flush=True)
    (H/f'strassen_nested_quota2_seven_three_three_one_ranktwo_m{m}.json').write_text(json.dumps(U,separators=(',',':'))+chr(10))
if __name__=='__main__':
 a=argparse.ArgumentParser();a.add_argument('--mode',type=int,default=0);main(a.parse_args())
