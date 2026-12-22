"""Known 12-term schemes on exact exceptional rays, direct dyad and rank-format reductions."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import marginal_pivots
def fmt(A):return [[str(v)for v in r]for r in A.tolist()]
def main():
 D=json.loads(Path('FMM-A1670-ranktwo-patch-exact-fat-point-certificate.json').read_text())
 I=json.loads(Path('FMM-A1666-original-ranktwo-correction-locus-probe.json').read_text())[D['i']]
 h,m=I['h'],I['m'];other=3-h-m
 _,S=read('FMM-A1457-full-r153-core-variant-0.json');R=S[-14:]
 A=json.loads(Path('FMM-A1454-cyclic-seven-surgery-result.json').read_text());L=dict(A['formula'][0][2]);P=marginal_pivots(tensor(R));U=[]
 for a in range(3):
    v=sp.Matrix([sp.Rational(L.get(i,0))for i in P[a]])
    if a==2:v=-v
    k=next(k for k,u in enumerate(v)if u)
    B=sp.Matrix.hstack(*(sp.eye(9)[:,j]for j in range(9)if j!=k),v)
    U.append(B.inv()*sp.Matrix(9,14,lambda i,j:sp.Rational(R[j][a].get(P[a][i],0))))
 W=[]
 for r0 in D['candidates']:
    r=sp.Matrix(r0).applyfunc(sp.Rational)
    Q=sp.Matrix.hstack(*r.T.nullspace()).T
    X=[Q*U[a][:8,:]if a==m else U[a][:8,:]if a==other else U[a]for a in range(3)]
    V={j:[A[:,j]for A in X]for j in range(14)if all(any(A[:,j])for A in X)}
    dims=[sp.Matrix.hstack(*(A[a]for A in V.values())).rank()for a in range(3)]
    ds=[sp.Matrix.hstack(*(sp.kronecker_product(A[a],A[b]) for A in V.values())).rank()for a,b in it.combinations(range(3),2)]
    def up(D):
       D=sorted(D)
       if D[0]<=1:return D[1]
       if D[0]==2 and D[1]==2 and D[2]<=3:return 3
       if D==[2,3,3] or D==[2,2,4]:return 4
       if D[0]==2 and D[1]<=3 and D[2]<=4:return 5
    R0=[]
    for k in range(2,7):
     for J in it.combinations(V,k):
       ds0=[sp.Matrix.hstack(*(sp.kronecker_product(V[j][a],V[j][b]) for j in J)).rank()for a,b in it.combinations(range(3),2)]
       d=[sp.Matrix.hstack(*(V[j][a]for j in J)).rank()for a in range(3)]
       q=min(*ds0,up(d)or k)
       if q<k:R0.append((J,k-q,d,ds0))
    total=0;sets=[]
    for J,d,*_ in R0:
       if d>total:total=d;sets=[J]
       for K,e,*_ in R0:
           if set(J)&set(K):continue
           if d+e>total:total=d+e;sets=[J,K]
    z=dict(ray=r0,active=list(V),dims=dims,paired_ranks=ds,small=len(R0),best=total,sets=sets,terms={j:[fmt(v)for v in a]for j,a in V.items()})
    print({k:v for k,v in z.items()if k!='terms'},flush=True);W.append(z)
 with Path('FMM-A1672-exact-residual-ray-native-recompression.json').open('x')as file:json.dump(W,file)
if __name__=='__main__':main()
