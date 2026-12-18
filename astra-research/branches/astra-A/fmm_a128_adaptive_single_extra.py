"""Adaptive exact prefix lift of arbitrary rank-one additions to the full D13 tangent space."""
from fmm_a127_unrestricted_extra_tensor import *
def enc(V,D):
    return Trit.enc((flat((i,j,k),D),a*b*c%3) for (i,a),(j,b),(k,c) in product(*[[(i,x) for i,x in enumerate(v) if x] for v in V]))

def test(E,t,d,v,s):
    u=enc(v,d)
    return not any(E.reduce(E.add(t,u if s==2 else u[::-1])))

def seed(E,t,d):
    L=[list(projvec(k,3)) for k in d]
    R=[]
    for a,b,c in product(*L):
        v=(tuple(a),tuple(b),tuple(c))
        for s in (1,2):
            if test(E,t,d,v,s):R.append((v,s))
    return R
def extend(A,V,S,Q,k,i):
    F=[t[:] for t in S]
    F[k].append(i)
    E,t,L,d,T=project(A,V,F)
    R=[]
    for v,s in Q:
       for a in range(3):
          b=list(v);b[k]=(*v[k],a);u=tuple(b)
          if test(E,t,d,u,s):R.append((u,s))
    return R,F,len(E.R)

def main():
  import sys
  src,pr,in0,out=map(Path,sys.argv[1:]);sh,T=data(src);P=json.loads(pr.read_bytes());X=json.loads(in0.read_bytes())
  I=next(v for v in X['results'] if len(v['ids'])==35);ids=I['ids']
  U,A=mk_compact(T,ids);V=[[coord(U[k],primitive(T[i][k])[0]) for k in range(3)] for i in ids]
  V=[[tuple(map(int,x)) for x in t] for t in V];A=np.asarray(A,dtype=np.int64)
  D=list(map(len,U));S=shapes(I['proof']['dual'],D);E,t,L,d,R=project(A,V,S)
  Q=seed(E,t,d);print('seed triples',d,len(Q),flush=True)
  H=[dict(indices=S,quotient_rank=prod(d)-len(E.R),survivors=len(Q),changed=None)]
  start=time.monotonic();cap=55
  while len(Q) and not all(len(v)==s for v,s in zip(S,D)) and time.monotonic()-start<cap and len(Q)<100000:
      options=[(k,i) for k in range(3) for i in range(D[k]) if i not in S[k]]
      best=None;step=[]
      for k,i in options:
          R,F,r=extend(A,V,S,Q,k,i);x=len(R)
          step.append(dict(mode=k,index=i,survive=x))
          if best is None or x<best[0]:best=(x,R,F,r,k,i)
          if x==0:break
          if time.monotonic()-start>=cap:break
      if best is None:break
      n,Q,S,r,k,i=best
      H.append(dict(indices=S,quotient_rank=prod(map(len,S))-r,survivors=n,changed=[k,i],options=step))
      print('step',k,i,list(map(len,S)),n,flush=True)
  with out.open('x') as q:json.dump(dict(format=sh,ids=ids,steps=H,excerpt=Q[:5],
      exactly_excluded=not bool(Q),elapsed=time.monotonic()-start,
      scope='Every rank-one addition in full 19x19x15 projects to a nonzero seed orbit. Coordinate extensions enumerate all lifts for each surviving projective triple; exclusion at any prefix is global.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
