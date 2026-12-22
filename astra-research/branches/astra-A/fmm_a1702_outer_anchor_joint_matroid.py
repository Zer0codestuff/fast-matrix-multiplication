"""Find all joint 2-core escape supports of up to 4 outside anchors, exact Q.
Only write under astra-A; use F2 circuit sensitivity to enumerate support,
then confirm over rational numbers. The quotient dimensions and all inputs
refer to the same physical A1457 153-product tape.
"""
from pathlib import Path
import collections as co,itertools as it,json,math
from fractions import Fraction as Q
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1237_portal_native_shears import ray
from flint import fmpz_mat
def bits(V):return sum(1<<j for j in V)
def ids(x):
 while x:
    t=x&-x;yield t.bit_length()-1;x^=t
def dep(V,I):
 return fmpz_mat([V[i]for i in I]).rank()<len(I)
def axescircs(S,h,N):
 M=pivots(X[h]for X in S[N:]);assert len(M)==13
 Y=co.defaultdict(list)
 for i,X in enumerate(S[:N]):
    U=ray(residue(X[h],M));assert U;Y[U].append(i)
 K=list(Y);G=[Y[z]for z in K];T=len(K)
 V=[];X=[]
 for U in K:
    d=math.lcm(*(z.denominator for _,z in U));a={j:int(d*z)for j,z in U}
    V.append([a.get(j,0)for j in range(36)])
    X.append(bits(j for j,z in a.items()if z&1))
 assert len(G)==len(set(X)) and all(X)
 ix={k:i for i,k in enumerate(X)}
 B=co.defaultdict(list);m3=set()
 for i,j in it.combinations(range(T),2):
    k=X[i]^X[j];B[k].append((i,j))
    if (t:=ix.get(k))is not None and t>j:m3.add((i,j,t))
 m4={tuple(sorted((*u,*v)))for p in B.values()for u,v in it.combinations(p,2)if len(set((*u,*v)))==4}
 m4.update(tuple(sorted((*I,j)))for I in m3 for j in range(T)if j not in I)
 D3={I for I in m3 if dep(V,I)}
 D4={I for I in m4 if not any(J in D3 for J in it.combinations(I,3)) and dep(V,I)}
 A=[set()for _ in range(5)]
 A[2]={bits(I)for g in G for I in it.combinations(g,2)}
 for d,E in ((3,D3),(4,D4)):
    A[d]={bits(I)for k in E for I in it.product(*(G[i]for i in k))}
 print('axis',h,'classes',T,'F2 distinct tests',len(m3),len(m4),'circuits on lines',len(D3),len(D4),
        'physical',*[len(A[d])for d in (2,3,4)],flush=True)
 return A,dict(axis=h,rank=len(M),classes=G,canonical_v=V,mod2=[len(m3),len(m4)],
               class_circuit=[sorted(D3),sorted(D4)],circuits=[sorted(A[d])for d in (2,3,4)])
def candidates(A,N):
 C=[set()for _ in range(5)]
 for B in A:
    C[3].update(B[3]);C[4].update(B[4])
 def inv(S,k):
    H=co.defaultdict(list)
    for I in S:
      for J in it.combinations(ids(I),k):H[J].append(I)
    return H
 for h,g in it.combinations(range(3),2):
    for x,y in it.product((2,3),repeat=2):
      j=x+y-4
      H=inv(A[g][y],j) if j else {():A[g][y]}
      for I in A[h][x]:
         for J in it.combinations(ids(I),j):
           for u in H.get(J,()):
              v=I|u;k=v.bit_count()
              if k==2:C[2].add(v)
              elif k<=4:C[k].add(v)
 # 2-support circuits from distinct modes are subseeds if ever present.
 O=[1<<i for i in range(N)]
 for I in C[2]:
    C[3].update(I|x for x in O if not I&x)
 for I in C[3]:
    C[4].update(I|x for x in O if not I&x)
 return C
def main():
 _,S=read('FMM-A1457-full-r153-core-variant-0.json');N=132
 assert len(S)==153
 A,Z=zip(*(axescircs(S,h,N)for h in range(3)))
 G=[set().union(*a)for a in A];H={I:sum(1<<h for h in range(3)if I in G[h]) for I in set().union(*G)}
 C=candidates(A,N);R=[]
 for k in (2,3,4):
    survivors=[];D=co.Counter()
    for I in C[k]:
       B=[0]*3
       v=I
       while v:
          d=H.get(v,0)
          for h in range(3):
             if d&(1<<h):B[h]|=v
          v=(v-1)&I
       J=(B[0]&B[1])|(B[0]&B[2])|(B[1]&B[2])
       D[sum(b.bit_count()for b in B)]+=1
       if J==I:
          survivors.append(dict(support=list(ids(I)),bad=[list(ids(b))for b in B]))
    survivors.sort(key=lambda t:t['support'])
    print(k,'candidates',len(C[k]),'survivors',len(survivors),'examples',survivors[:8],flush=True)
    R.append(dict(k=k,candidates=len(C[k]),hits=dict(D),survivors=survivors))
 with Path('FMM-A1702-outer-anchor-joint-matroid-result.json').open('x')as file:json.dump(dict(source='FMM-A1457-full-r153-core-variant-0.json',axis=Z,coverage=R),file,indent=2)
if __name__=='__main__':main()
