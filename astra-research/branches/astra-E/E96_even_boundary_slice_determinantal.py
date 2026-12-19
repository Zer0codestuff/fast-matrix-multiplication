"""Small Hilbert-function lower bound for rank of a codimension-one slice space."""
from itertools import product,combinations,permutations,combinations_with_replacement
from collections import defaultdict
from pathlib import Path
import sys,json,time
from sympy import Matrix
from flint import nmod_mat
import numpy as np
from E68_even_full_boundary_packets import read,reduce
from koszul_collision_packet_bounds import P
p=Path(__file__).parent
def run(N,j,mask=(0,255,85)):
    T,_r,V=reduce(read(N)['boundary',j]);n=len(V)
    T=[tuple(Matrix(q)for q in X)for X in T]
    special=Matrix.hstack(*(T[i][0]for i in range(0,12,3)))
    H=Matrix.hstack(*(v for i in range(0,12,3)for v in T[i][1:]),*(v for X in T[12:] for v in X))
    G=Matrix.hstack(*H.columnspace());assert G.cols==n-4 and Matrix.hstack(G,special).det()
    make=Matrix.hstack(G,special).inv()[:n-4,:]
    U=[[make*V for V in X] for X in T]
    assert Matrix([[u*v for u in U[i][1] for v in U[i][2]] for i in range(0,12,3)]).rank()==4
    E=[U[i][j]for i in range(0,12,3)for j in (1,2)]
    def mod(x):return int(x.p)*pow(int(x.q),-1,P)%P
    DD=[]
    for i,m in enumerate(mask):
       A=Matrix.hstack(*(E[k]for k in range(8)if m&(1<<k)))if m else Matrix.zeros(11,0)
       B=Matrix.hstack(*A.T.nullspace()).transpose();assert B*A==Matrix.zeros(B.rows,A.cols)
       DD.append(B)
    for X in U[:12]:
       assert any(any(U0) and D*U0==Matrix.zeros(D.rows,1)for D,U0 in zip(DD,X))
    L=[tuple(D*X for D,X in zip(DD,W))for W in U[12:]]
    d=tuple(D.rows for D in DD)
    Core=np.zeros(d,dtype=np.int64)
    for X in L:
       W=[[mod(z)for z in v]for v in X]
       Core=(Core+np.multiply.outer(np.multiply.outer(W[0],W[1])%P,W[2])%P)%P
    # In 11-D first mode, basis is full.
    R=nmod_mat(Core.reshape(d[0],-1).tolist(),P).rank();assert R==d[0]==11
    V=[[dict((u,int(w))for u,w in enumerate(Core[:,i,j])if w)for j in range(d[2])]for i in range(d[1])]
    def times(f,g):
       h=defaultdict(int)
       for u,x in f.items():
          for v,y in g.items():h[tuple(sorted(u+v))]+=x*y
       return {v:w%P for v,w in h.items()if w%P}
    V=[[{(u,):w for u,w in z.items()}for z in r]for r in V]
    ans={'N':N,'i':j,'mask':mask,'shape':d,'prime':P,'minor_degree':{}}
    for k in (2,3):
       ex=list(combinations_with_replacement(range(d[0]),k));O=[];sparse=[]
       perms=[(J,(-1)**sum(J[a]>J[b]for a,b in combinations(range(k),2)))for J in permutations(range(k))]
       for I,J in product(combinations(range(d[1]),k),combinations(range(d[2]),k)):
          Z=defaultdict(int)
          for q,sg in perms:
             m={( ):sg}
             for a,b in enumerate(q):m=times(m,V[I[a]][J[b]])
             for u,w in m.items():Z[u]+=w
          o=[Z[u]%P for u in ex];O.append(o)
          sparse.append({i:x for i,x in zip(ex,o)if x})
       r=nmod_mat(O,P).rank()
       ans['minor_degree'][k]=dict(monomials=len(ex),minors=len(O),rank=r,quotient_upper=len(ex)-r)
       print(k,ans['minor_degree'][k],flush=True)
       # Multiples by every linear form -- exact finite Macaulay matrix.
       ex2=list(combinations_with_replacement(range(d[0]),k+1));lookup={a:i for i,a in enumerate(ex2)}
       Au=nmod_mat(O,P);B0,_=Au.rref()
       base=[{ex[i]:int(B0[j,i])for i in range(len(ex))if B0[j,i]}for j in range(r)]
       mult=[]
       for f in base:
           for u in range(d[0]):
               v=[0]*len(ex2)
               for I,a in f.items():v[lookup[tuple(sorted(I+(u,)))]]=a
               mult.append(v)
       r2=nmod_mat(mult,P).rank()
       ans['minor_degree'][k]['macaulay_d+1']=dict(monomials=len(ex2),rank=r2,quotient_upper=len(ex2)-r2)
       print('mult',k+1,ans['minor_degree'][k]['macaulay_d+1'],flush=True)
    (p/f'E96-EVEN-BOUNDARY-SLICE-HILBERT-n{N}-i{j}.json').write_text(json.dumps(ans,indent=2)+'\n')
if __name__=='__main__':run(*map(int,sys.argv[1:]))
