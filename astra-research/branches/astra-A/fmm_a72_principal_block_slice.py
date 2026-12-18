"""Rebuild integral global principal atoms by low-rank slice bases in saturated coordinates."""
from fmm_a34_force_smith_contact import *
from fmm_a53_principal_partition_floor import flat,addmap
from fmm_a06_quotient_flip import tensor
from random import Random
from itertools import product

def mk_compact(T,ids):
    R=[list(map(primitive,T[i])) for i in ids]
    U=[];Y=[]
    for k in range(3):
       vv=[t[k][0] for t in R]
       d,B,C=smith(list(zip(*vv)))
       U.append([tuple(map(F,b)) for b in B])
       yy=[coord(B,v) for v in vv]
       Y.append(yy)
    ds=list(map(len,U));co={}
    for i,t in enumerate(R):
       u=t[0][1]*t[1][1]*t[2][1]
       f=tuple(Y[k][i] for k in range(3))
       addmap(co,flat(f,ds),u)
    assert all(v.denominator==1 for v in co.values())
    A=[[[0]*ds[2] for _ in range(ds[1])] for _ in range(ds[0])]
    for p,w in co.items():
       a,q=divmod(p,ds[1]*ds[2]);b,c=divmod(q,ds[2]);A[a][b][c]=int(w)
    return U,A

def rot(A,k):
   m,n,p=len(A),len(A[0]),len(A[0][0])
   if k==0:return A
   if k==1:return [[[A[i][j][l] for i in range(m)] for l in range(p)] for j in range(n)]
   return [[[A[i][j][l] for j in range(n)] for i in range(m)] for l in range(p)]

def rk_mat(M,p=None):
    if p is None:return len(M)-len(model([tuple(map(F,row)) for row in M]))
    return len(M)-len(model([tuple(x%P for x in row) for row in M],True))

def matrix(v,n,p):
    return [v[i*p:(i+1)*p] for i in range(n)]
def coords(a,s):
    return [sum(x*y for x,y in zip(s,col)) for col in zip(*a)]

def scorebasis(A,n,p,B):
    return sum(rk_mat(matrix(coords(A,w),n,p)) for w in B)

def find_basis(A,k,seconds):
  start=time.monotonic();a=rot(A,k);m,n,p=len(a),len(a[0]),len(a[0][0])
  V=[tuple(z for r in X for z in r) for X in a]
  rank0=scorebasis(V,n,p,eye(m))
  B=eye(m);sc0=rank0
  # Exact elementary integer changes of slicing basis.
  for q in range(12):
     best=None
     for i,j in product(range(m),repeat=2):
       if i==j:continue
       for u in (-3,-2,-1,1,2,3):
         R=B.copy();R[i]=[x+u*y for x,y in zip(B[i],B[j])]
         old=rk_mat(matrix(coords(V,B[i]),n,p))
         M=matrix(coords(V,R[i]),n,p)
         if rk_mat(M,True)>=old:continue
         r=rk_mat(M)
         if r<old and (best is None or old-r>best[0]):best=(old-r,R)
     if best is None:break
     w,B=best;sc0-=w
  assert abs(det(B))==1 and scorebasis(V,n,p,B)==sc0
  # Weighted bases from short primitive slice combinations. A modular
  # rank is only a sieve; final costs and determinant are exact.
  Q={tuple(u) for u in B};short={}
  for n0 in (1,2,3):
     for J in combinations(range(m),n0):
        for Z in product((-1,1),repeat=n0-1):
           v=[0]*m
           for j,z in zip(J,(1,*Z)):v[j]=z
           Q.add(tuple(v))
  for v in Q:
      r=rk_mat(matrix(coords(V,v),n,p),True)
      short[v]=r
  R=[];best=(sc0,B)
  for v in sorted(Q,key=lambda v:(short[v],sum(x!=0 for x in v),v)):
     u=list(v)
     if not model(R+[u],False,False):
        R.append(u)
        if len(R)==m:break
  dc=det(R);ss=scorebasis(V,n,p,R)
  if abs(dc)==1 and ss<best[0]:best=ss,R
  return dict(mode=k,dimension=[m,n,p],integer_basis=best[1],integer_slice_sum=best[0],
              initial_slice_sum=rank0,weighted_Q_slice_sum=ss,weighted_Q_basis=R,weighted_basis_determinant=dc)

def reconstruct(d,B,basis,U):
   k=B['mode'];A=rot(d,k);U=U[k:]+U[:k];M=B[basis]
   W=matinv([list(map(F,row)) for row in M]);r=[]
   for j0,f in enumerate(M):
     E=[[sum(v*u for v,u in zip(f,row)) for row in zip(*a)] for a in zip(*A)]
     dd,L,R=smith(E)
     x=mix(U[0],[t[j0] for t in W])
     for d0,l,r0 in zip(dd,L,R):
       y=mix(U[1],l);z=sc(mix(U[2],r0),d0)
       r.append((x,y,z)[-k:]+(x,y,z)[:-k] if k else (x,y,z))
   return r
def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('blocks',type=Path);p.add_argument('out',type=Path)
  p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
  start=time.monotonic();sh,T=data(a.input)
  R=json.loads(a.blocks.read_bytes());out=[]
  for B in R['optimal_relaxed_partition']:
     ids=B['ids'];Y,A=mk_compact(T,ids)
     rows=[find_basis(A,k,a.seconds) for k in range(3)]
     r=dict(ids=ids,old_count=len(ids),results=rows);out.append(r);print([len(v) for v in Y],len(ids),
       [(x['integer_slice_sum'],x['weighted_Q_slice_sum'],x['weighted_basis_determinant']) for x in rows],flush=True)
     q=min(rows,key=lambda x:x['integer_slice_sum'])
     if q['integer_slice_sum']<=len(ids):
        Z=reconstruct(A,q,'integer_basis',Y);assert len(Z)==q['integer_slice_sum']
        U=[t for i,t in enumerate(T) if i not in ids]+Z
        f=a.out.with_name(a.out.stem+'-scheme.json');render(sh,U,f)
        r['replacement']=dict(file=str(f),count=len(U));break
     assert time.monotonic()-start<a.seconds
  with a.out.open('x') as q:json.dump(dict(format=sh,rank=len(T),atoms=out,
      scope='Exact integral atom compression. Slice basis search is heuristic; no rank lower bounds.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
