"""Look for exact width-nine upper witnesses on finite residual planes."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from flint import fmpq as Q,fmpq_mat as Mat
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import marginal_pivots
def fmt(A):return [[str(v)for v in r]for r in A.tolist()]
def main():
 _,S=read('FMM-A1457-full-r153-core-variant-0.json');R=S[-14:]
 A=json.loads(Path('FMM-A1454-cyclic-seven-surgery-result.json').read_text());L=dict(A['formula'][0][2]);P=marginal_pivots(tensor(R));U=[]
 for a in range(3):
    v=sp.Matrix([sp.Rational(L.get(i,0))for i in P[a]])
    if a==2:v=-v
    k=next(k for k,u in enumerate(v)if u)
    B=sp.Matrix.hstack(*(sp.eye(9)[:,j]for j in range(9)if j!=k),v)
    U.append(B.inv()*sp.Matrix(9,14,lambda i,j:sp.Rational(R[j][a].get(P[a][i],0))))
 W=[]
 for J in json.loads(Path('FMM-A1680-same-axis-rank9-exceptional-planes-pilot.json').read_text()):
  h=J['h']
  for i,D in enumerate(J['cases']):
    if D['comm'] or D['koszul']and D['koszul']['rank']>9*D['koszul']['atom']:continue
    P0=sp.Matrix(D['quotient']).applyfunc(sp.Rational)
    X=[P0*U[a][:8,:]if a==h else U[a]for a in range(3)]
    V={j:[A[:,j]for A in X]for j in range(14)if all(any(A[:,j])for A in X)}
    dims=[sp.Matrix.hstack(*(A[a]for A in V.values())).rank()for a in range(3)]
    def up(D):
       D=sorted(D)
       if D[0]<=1:return D[1]
       if D[0]==2 and D[1]==2 and D[2]<=3:return 3
       if D==[2,3,3] or D==[2,2,4]:return 4
       if D[0]==2 and D[1]<=3 and D[2]<=4:return 5
    banks={k:{i:sp.kronecker_product(A[a],A[b])for i,A in V.items()}for k,(a,b)in enumerate(it.combinations(range(3),2))}
    def qr(T):
       return Mat([[Q(str(x))for x in z]for z in T.tolist()]).rank()
    ds=[qr(sp.Matrix.hstack(*A.values())) for A in banks.values()]
    small=[]
    for k in range(2,5):
     for S in it.combinations(V,k):
       q=min(qr(sp.Matrix.hstack(*(A[j]for j in S)))for A in banks.values())
       d=[qr(sp.Matrix.hstack(*(V[j][a]for j in S)))for a in range(3)]
       q=min(q,up(d)or k)
       if q<k:small.append((S,k-q,d))
    total=0;sets=[]
    for S,d,*_ in small:
       if d>total:total=d;sets=[S]
       for K,e,*_ in small:
           if set(S)&set(K):continue
           if d+e>total:total=d+e;sets=[S,K]
    z=dict(h=h,i=i,sources=D['sources'],n=len(V),dims=dims,paired_ranks=ds,small=len(small),best=len(V)-total,sets=sets,terms={j:[fmt(v)for v in a]for j,a in V.items()})
    print({k:v for k,v in z.items()if k!='terms'},flush=True);W.append(z)
 with Path('FMM-A1683-native-surviving-plane-simple-upper.json').open('x')as file:json.dump(W,file)
if __name__=='__main__':main()
