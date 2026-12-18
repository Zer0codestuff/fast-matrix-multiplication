"""Adaptive filter for rank<=2 corrections via simultaneous small factor-support spaces."""
from fmm_a128_adaptive_single_extra import *
def subkey(V,d):
    S=Span(V)
    # Back reduction for a unique RREF, independently of generator order.
    z=[];j0=[]
    for j,w in sorted(S.B.items(),reverse=True):
       x=list(w)
       for i,r in zip(j0,z):
          c=x[i]
          if c:x=[(u-c*v)%3 for u,v in zip(x,r)]
       z.append(tuple(x));j0.append(j)
    return tuple(reversed(z))
def spaces(d):
    S=[tuple(v) for v in projvec(d,3)];R={(u,) for u in S}
    for x,y in combinations(S,2):R.add(subkey([x,y],d))
    return sorted(R)
def product_check(E,t,d,spaces):
    B=Trit();B.R=E.R.copy()
    for b in product(*spaces):B.addbasis(enc(b,d))
    return not any(B.reduce(t))
def ext_space(B,d):
    R=set()
    for z in product(range(3),repeat=len(B)):
       R.add(tuple((*w,a) for w,a in zip(B,z)))
    if len(B)<2:R.add(tuple((*w,0) for w in B)+((0,)*(d-1)+(1,),))
    return R
def identities(d):
    return [tuple(int(i==j) for j in range(d)) for i in range(d)]
def seed_spaces(E,t,d):
    S=[]
    for k in range(3):
       W=[identities(u) for u in d]
       A=[]
       for q in spaces(d[k]):
          W[k]=q
          if product_check(E,t,d,W):A.append(q)
       S.append(A)
    return S
def tri(E,t,d,S):
    i,j,k=sorted(range(3),key=lambda j:len(S[j]))
    A=[];pairs=0
    for u,v in product(S[i],S[j]):
       W=[None]*3;W[i]=u;W[j]=v;W[k]=identities(d[k])
       if not product_check(E,t,d,W):continue
       pairs+=1
       for q in S[k]:
          W[k]=q
          if product_check(E,t,d,W):A.append(tuple(W))
    return A,pairs
def stretch(A,V,S,Q,k,i):
    F=[t[:] for t in S];F[k].append(i)
    E,t,L,d,T=project(A,V,F)
    R=[]
    for v in Q:
       for a in ext_space(v[k],d[k]):
          U=list(v);U[k]=a
          if product_check(E,t,d,U):R.append(tuple(U))
    return R,F,len(E.R)
def main():
  import sys
  src,pr,in0,out=map(Path,sys.argv[1:]);sh,T=data(src);P=json.loads(pr.read_bytes());X=json.loads(in0.read_bytes());ids=X['ids']
  U,A=mk_compact(T,ids);V=[[coord(U[k],primitive(T[i][k])[0]) for k in range(3)] for i in ids]
  V=[[tuple(map(int,x)) for x in t] for t in V];A=np.asarray(A,dtype=np.int64)
  D=list(map(len,U));S=X['steps'][-1]['indices'];E,t,L,d,R=project(A,V,S)
  mode=seed_spaces(E,t,d);Q,pairs=tri(E,t,d,mode)
  print('initial subspaces',list(map(len,mode)),pairs,len(Q),flush=True)
  H=[dict(indices=S,quotient_rank=prod(d)-len(E.R),survivors=len(Q),initial_single_counts=list(map(len,mode)),initial_pair_count=pairs)]
  start=time.monotonic();cap=45
  while len(Q) and not all(len(v)==s for v,s in zip(S,D)) and time.monotonic()-start<cap and len(Q)<40000:
      options=[(k,i) for k in range(3) for i in range(D[k]) if i not in S[k]]
      best=None;step=[]
      for k,i in options:
          R,F,r=stretch(A,V,S,Q,k,i);x=len(R);step.append([k,i,x])
          if best is None or x<best[0]:best=(x,R,F,r,k,i)
          if x==0 or time.monotonic()-start>=cap:break
      if best is None:break
      n,Q,S,r,k,i=best
      H.append(dict(indices=S,quotient_rank=prod(map(len,S))-r,survivors=n,changed=[k,i],options=step))
      print('step',k,i,list(map(len,S)),n,flush=True)
  with out.open('x') as q:json.dump(dict(format=sh,ids=ids,steps=H,excerpt=Q[:6],
      no_tucker2_extra=not bool(Q),elapsed=time.monotonic()-start,
      scope='Completely unrestricted rank<=2 tensor additions have Tucker support at most 2 in each mode. Exhaustive Grassmann lifts allow current projected dimensions to rise from 1 to 2.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
