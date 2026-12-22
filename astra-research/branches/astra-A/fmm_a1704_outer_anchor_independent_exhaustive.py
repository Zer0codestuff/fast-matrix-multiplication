"""Orthogonal rewind: direct input parse, Sympy algebra, F3 projective
line incidence, exact FLINT rational confirmation, direct combinadic sweep.
"""
from pathlib import Path
import collections as co,itertools as it,subprocess,json
from flint import fmpq as Q,fmpq_mat as M
import sympy as sp
def read():
 v=json.loads(Path('FMM-A1457-full-r153-core-variant-0.json').read_text())
 D=v['formula']
 return [[{int(j):str(c)for j,c in W}for W in X]for X in D]
def count(S,h):
 X=sp.Matrix(153,36,lambda i,j:sp.Rational(S[i][h].get(j,'0')))
 Z=X[132:,:];U=sp.Matrix.hstack(*Z.nullspace())
 assert U.shape==(36,23) and (Z*U).is_zero_matrix
 J=X[:132,:]*U
 G=co.defaultdict(list)
 for i,r in enumerate(J.tolist()):
    c=next(x for x in r if x);G[tuple(x/c for x in r)].append(i)
 V=list(G);I=list(G.values());N=len(V);assert N==93 and all(I)
 def primitive(r):
    b=sp.ilcm(*(x.q for x in r));a=[int(x*b)for x in r];g=sp.igcd(*a);return [x//g for x in a]
 def norm(v):
    x=next((x for x in v if x),0)
    return tuple((c*x)%3 for c in v)if x else ()
 W=[list(map(lambda x:x%3,primitive(r)))for r in V]
 V=[[Q(str(x))for x in r]for r in V];H={norm(r):i for i,r in enumerate(W)};assert len(H)==N and ()not in H
 L=co.defaultdict(list);T=set()
 for a,b in it.combinations(range(N),2):
    for eps in (1,-1):
       r=norm(tuple((x+eps*y)%3 for x,y in zip(W[a],W[b])))
       assert r;L[r].append((a,b));c=H.get(r,-1)
       if c>=0:
          assert c not in (a,b)
          T.add(tuple(sorted((a,b,c))))
 q4={tuple(sorted((*a,*b)))for E in L.values()for a,b in it.combinations(E,2)if len(set((*a,*b)))==4}
 q4.update(tuple(sorted((*A,j)))for A in T for j in range(N)if j not in A)
 C={3:{A for A in T if M([V[i]for i in A]).rank()==2}}
 C[4]={A for A in q4 if not any(B in C[3]for B in it.combinations(A,3)) and M([V[i]for i in A]).rank()==3}
 D={2:{tuple(A)for g in I for A in it.combinations(g,2)}}
 for k in (3,4):
    D[k]={tuple(sorted(A))for E in C[k]for A in it.product(*(I[i]for i in E))}
 print(h,'F3 candidates',len(T),len(q4),'exact circuits',*(len(D[k])for k in (2,3,4)),flush=True)
 return D,M([[Q(str(x))for x in r]for r in X.tolist()])
def main():
 S=read();assert len(S)==153
 A,V=zip(*(count(S,h)for h in range(3)))
 B=subprocess.run(['./fmm_a1704_outer_anchor_independent_exhaustive'],check=True,text=True,capture_output=True,
  input=''.join(' '.join(map(str,(h,k,*I)))+'\n'for h in range(3)for k in (2,3,4)for I in A[h][k]))
 print(B.stderr,flush=True)
 D=co.defaultdict(list)
 for line in B.stdout.splitlines():
    k,*J=map(int,line.split());I=J[:k]
    D[k].append(dict(support=I,bad=[[i for j,i in enumerate(I)if (v>>j)&1]for v in J[k:]]))
 Y=json.loads(Path('FMM-A1702-outer-anchor-joint-matroid-result.json').read_text())
 Z=json.loads(Path('FMM-A1703-outer-anchor-clean-pin-walk-result.json').read_text())
 for R in Y['coverage']:assert R['survivors']==D[R['k']]
 U=[r.tolist()for r in V]
 def rank(h,I):return M([U[h][i]for i in I]).rank()
 B=tuple(range(132,153));traces=[]
 for R in Z:
    for G in R['cases']:
       J=G['I'];T=list(J);K=[[],[],[]]
       if G['walk']is None:continue
       for i,h,g in G['walk']:
          assert h!=g and i in T
          assert all(rank(j,B+tuple(K[j]))==13+len(K[j])for j in range(3))
          O=list(x for x in T if x!=i)
          assert rank(h,[*B,*K[h],*O,i])==rank(h,[*B,*K[h],*O])+1
          assert rank(g,[*B,*K[g],i])==13+len(K[g])+1
          K[g].append(i);T=O
          assert all(rank(j,[*K[j],t])==len(K[j])+1 for t in T for j in range(3))
       assert not T
       traces.append(dict(I=J,walk=G['walk']))
 print('replayed pins',len(traces),'successful steps',sum(len(G['walk'])for G in traces),flush=True)
 with Path('FMM-A1704-outer-anchor-independent-exhaustive-result.json').open('x')as file:
    json.dump(dict(exhaustive=B and {i:__import__('math').comb(132,i)for i in range(1,5)},confirmed=D,pins=traces),file,indent=2)
if __name__=='__main__':main()
