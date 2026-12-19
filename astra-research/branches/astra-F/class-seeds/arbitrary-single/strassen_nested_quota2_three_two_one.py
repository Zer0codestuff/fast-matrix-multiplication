#!/usr/bin/env python3
"""Conservative native-output atlas at q=2, k=6 for the 3+2+1 coset occupancy."""
from strassen_nested_quota2_three_three import *
from itertools import combinations_with_replacement
import argparse

def basis_spaces(d):
    if not d:return [()]
    V=set()
    for C in combinations(range(1,16),d):
        P=len(system_cols(C))
        if P!=d:continue
        r=[0]
        for b in C:r.extend([x^b for x in r])
        V.add(tuple(sorted(r))[1:])
    assert len(V)==(1,15,35,15,1)[d]
    return [tuple(system_cols(T).values()) for T in sorted(V)]

def out_atlas(m,with_matrices=False):
    F=[bitcode(t[m]) for t in F0];S=[len(system_cols(F[k] for k in bits(x))) for x in range(128)]
    r=[0,1,3,5,7]
    D=[]
    for e in product(range(5),repeat=7):
        u=sum(r[v] for v in e)
        if u<7 or 4 in e:continue # single-leaf case already impossible
        R=sum(S[sum(1<<j for j,k in enumerate(e) if k>=t)] for t in range(1,5))
        if R<=4:D.append(e)
    W={d:basis_spaces(d) for d in range(1,4)};Z=set();obs=Counter();matrices=set()
    for E in D:
      I=sorted((i for i,d in enumerate(E) if d),key=lambda j:(-E[j],j));N=[]
      def go(k,B):
        if k==len(I):
          R={};d=0
          def coord(y):
             z=0
             while y:
               j=y.bit_length()-1
               if j in R:u,v=R[j];y^=u;z^=v
               else:return None
             return z
          for u in B:
              if u:
                R[u.bit_length()-1]=(u,1<<d);d+=1
          assert d==4
          L=[() for _ in range(7)]
          for i,Q in zip(I,N):
              U=[0]
              for w in Q:U.extend([u^w for u in U])
              L[i]=tuple(sorted(coord(sum(v<<(4*j) for j in bits(F[i]))) for v in U if v))
          Z.add(tuple(L))
          if with_matrices:matrices.add((tuple(L),tuple(w for w in B if w)))
          obs[tuple(sorted((x for x in E if x),reverse=True))]+=1
          return
        i=I[k]
        for Q in (W[E[i]] if k else (tuple(1<<i for i in range(E[i])),)):
           R=B
           for v in Q:R=add(R,sum(v<<(4*j) for j in bits(F[i])))
           if sum(bool(w) for w in R)>4:continue
           N.append(Q);go(k+1,R);N.pop()
      go(0,(0,)*16)
    # Collapse each H to its complete fiber occupancy under all epimorphisms H -> F2^2.
    O=set()
    for X in Z:
      for a,b in permutations(range(1,16),2):
       V=[]
       for C in X:
         cnt=[0]*4
         for x in C:cnt[(((x&a).bit_count()%2)) | (((x&b).bit_count()%2)<<1)]+=1
         V.append(tuple(cnt))
       O.add(tuple(V))
    return (Z,O,obs,len(D),matrices) if with_matrices else (Z,O,obs,len(D))

def main(args):
    m=args.mode;in0=H/f'strassen_nested_universal_quota2_pair_m{m}.log'
    A={tuple(tuple(dec(v)) for v in map(int,l.split()[1:])) for l in in0.read_text().splitlines() if l.startswith('pairprofile ')}
    B={tuple(tuple(dec(v)) for v in p) for p in rank3(m)}
    from strassen_nested_quota2_three_three import relaxed_one_leaf
    import strassen_nested_quota2_three_three as s
    s.combinations_with_replacement=combinations_with_replacement
    C=relaxed_one_leaf()
    Z,O,obs,num=out_atlas(m)
    print(m,'dimension patterns',num,'canonical output frames',len(Z),'fiber profiles',len(O),'counts',obs,flush=True)
    results=[]
    for tag,F in (('low',A),('rank3_new',B-A),('relaxed-native',C-A-B)):
      L=[];hist=Counter()
      for p in sorted(F):
        R=[tuple([7-len(x)]+[x.count(j) for j in (1,2,3)]) for x in p]
        b0=0
        for y in O:
           k=0

           for x,z in zip(R,y):
               d=sum(z).bit_length();f=(0,1,3,5,7)[d]
               k+=min(f,sum(min(a,b) for a,b in zip(x,z)))
           b0=max(k,b0)
           if b0>=7:break
        hist[b0]+=1
        if b0>=7:L.append(p)
      print(tag,len(F),'surviving',len(L),'hist',dict(hist),flush=True)
      results.append({'family':tag,'profiles':len(F),'survivors':L,'hist':hist})
    V={'mode':m,'output_frames':len(Z),'fiber_profiles':len(O),'results':results,'stored_output':sorted(Z)}
    (H/f'strassen_nested_quota2_three_two_one_m{m}.json').write_text(json.dumps(V,separators=(',',':'))+chr(10))
if __name__=='__main__':
 a=argparse.ArgumentParser();a.add_argument('--mode',type=int,default=0);main(a.parse_args())
