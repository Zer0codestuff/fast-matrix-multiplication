"""Enumerate simultaneously reservable pin groups and exact sparsity certificates."""
from pathlib import Path
import itertools as it,json,collections as co,random
import sympy as sp
from flint import fmpq as Q,fmpq_mat as M
from fmm_a1738_new_10cubed_two_flag_clean_pins import apply,mat
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul
def cv(x):return sp.Matrix(x).applyfunc(sp.Rational)
def sets(V):
 R=[];E=[[not V[j]['f'].dot(V[i]['paired'][V[j]['h']]) if V[i]['h']!=V[j]['h'] else True for j in range(len(V))]for i in range(len(V))]
 for m in range(1,1<<len(V)):
    I=[i for i in range(len(V))if (m>>i)&1]
    G=[[i for i in I if V[i]['h']==h]for h in range(3)]
    if not any(all(E[i][j]for a,b in it.combinations(H,2)for i in G[a]for j in G[b])for H in it.permutations(range(3))):continue
    if any(L and sp.Matrix.hstack(*(V[i]['f']for i in L)).rank()!=len(L)for L in G):continue
    R.append(tuple(I))
 return sorted(R,key=lambda q:(-len(q),q))
def kernel(P,h,d):
 A=[v['f'].T for v in P if v['h']==h]
 if not A:return sp.eye(d)
 U=sp.Matrix.vstack(*A)
 K=list(U.nullspace());D=sp.Matrix.hstack(*K);p=list(U.rref()[1]);J=sp.eye(d)[:,p]*U[:,p].inv()
 return D.row_join(J).inv()[:len(K),:]
def flatmat(T,h,d):
 a,b=(h+1)%3,(h+2)%3
 M=sp.zeros(d[h],d[a]*d[b])
 for i,z in T.items():M[i[h],i[a]*d[b]+i[b]]=z
 return M
def fq(A):return M([[Q(str(x))for x in r]for r in A.tolist()])
def echelon(A):
 B,r=A.rref();return [next(j for j,v in enumerate(w)if v)for w in B.tolist()[:r]]
def fixed(E,B,k):
 n,d=E.shape
 # An affine rank obstruction if a fully specified minor already exceeds rank k.
 for r in range(n,k,-1):
  for I in it.combinations(range(n),r):
    J=[j for j in range(d)if all((i,j)not in B for i in I)]
    if len(J)<=k:continue
    W=fq(E.extract(I,J));pv=echelon(W)
    if len(pv)>k:
       Q0=[J[j]for j in pv[:k+1]];R=echelon(fq(E.extract(I,Q0)).transpose());U=[I[i]for i in R[:k+1]]
       return dict(rows=U,cols=Q0,det=str(E.extract(U,Q0).det()))
def main():
 _,S=read('FMM-A1725-six-reciprocal-contacts-t1-r153.json')
 P=json.loads(Path('FMM-A1746-new-small-core-rankone-pin-catalogue-result.json').read_text())
 D=[]
 for g in P:
    I=g['I'];T,d=compact(tensor([S[i]for i in I]));V=[dict(h=p['h'],f=cv(p['f']),paired=[cv(u)if u is not None else None for u in p['paired']])for p in g['pins']]
    R=sets(V);print(I,'maxpins',len(R[0]),'routes',len(R),flush=True);done=None;tests=[]
    for J in R:
       if len(J)<len(R[0])-2:break
       J0=[V[i]for i in J]
       U=[kernel(J0,h,d[h])for h in range(3)];Y=T.copy();x=[M.rows for M in U];k=len(I)-1-len(J)
       for h in range(3):Y=apply(Y,h,U[h])
       V0=[dict(h=p['h'],paired=[U[h]*T if T is not None else None for h,T in enumerate(p['paired'])])for p in J0]
       for h in range(3):
          a,b=(h+1)%3,(h+2)%3;E=flatmat(Y,h,x);B=set()
          for p in V0:
             W=[list(range(x[h]))if v is None else [i for i,z in enumerate(v)if z]for h,v in enumerate(p['paired'])]
             B.update((i,j*x[b]+k)for i,j,k in it.product(W[h],W[a],W[b]))
          hit=fixed(E,B,k)
          if hit:
             done=dict(pins=J,h=h,k=k,shape=x,fixed=hit);break
       if done:break
       if len(tests)<3:tests.append(dict(pins=J,ranks=[fq(flatmat(Y,h,x)).rank()for h in range(3)],shape=x,k=k))
    print('  ',done if done else tests,flush=True)
    D.append(dict(I=I,closed=done,tests=tests))
 with Path('FMM-A1747-small-core-pin-routes-result.json').open('x')as file:json.dump(D,file,indent=2)
if __name__=='__main__':main()
