"""One/two arbitrary rank-one extra terms in a small exact coordinate projection."""
from fmm_a124_multi_axis_second_order import *
def shapes(cp,D):
    S=[set() for _ in range(3)]
    for h,c in cp:
        i,w=divmod(h,D[1]*D[2]);j,k=divmod(w,D[2])
        for k0,x in enumerate((i,j,k)):S[k0].add(x)
    return list(map(sorted,S))

def project(A,V,inds):
    D=list(map(len,inds))
    E=Trit();L=list(columns(D,[[tuple(x[i] for i in inds[k]) for k,x in enumerate(v)] for v in V]))
    for k,j in L:E.addbasis(j)
    T=A[np.ix_(*inds)]
    t=Trit.enc((flat(index,D),int(T[index])) for index in product(*map(range,D)))
    return E,t,L,D,T

def residual(E,t):
    a,b=t
    for j,(x,y) in sorted(E.R.items()):
        p=1<<j
        if a&p:a,b=E.add((a,b),(y,x))
        elif b&p:a,b=E.add((a,b),(x,y))
    return a,b

def linear_ext(E,t,D,ax):
    rem=[i for i in range(3) if i!=ax]
    C=[]
    for v in projvec(D[ax],3):
       U=Trit();U.R=E.R.copy()
       for w in product(*[range(D[k]) for k in rem]):
           q=[0,0,0]
           for i,j in zip(rem,w):q[i]=j
           z=[]
           for i,a in enumerate(v):
              if a:q[ax]=i;z.append((flat(q,D),a))
           U.addbasis(Trit.enc(z))
       if not any(U.reduce(t)):C.append(v)
    return C

def enumer(E,t,D):
    z=residual(E,t);assert any(z);Q={}
    for v in product(*[list(projvec(d,3)) for d in D]):
       w=Trit.enc((flat((i,j,k),D),a*b*c%3) for (i,a),(j,b),(k,c) in product(*[list(enumerate(x)) for x in v]) if a*b*c%3)
       p=residual(E,w)
       if any(p):
          Q.setdefault(p,(v,1));Q.setdefault(p[::-1],(v,2))
    hits=[]
    if z in Q:hits.append(dict(extra=1,parts=[Q[z]]))
    for p,w in Q.items():
       q=Trit.add(z,p[::-1])
       if q in Q:hits.append(dict(extra=2,parts=[w,Q[q]]));break
    return len(Q),hits

def main():
  import sys
  src,pr,in0,out=map(Path,sys.argv[1:]);sh,T=data(src);P=json.loads(pr.read_bytes());X=json.loads(in0.read_bytes())
  I=next(v for v in X['results'] if len(v['ids'])==35);ids=I['ids']
  U,A=mk_compact(T,ids);V=[[coord(U[k],primitive(T[i][k])[0]) for k in range(3)] for i in ids]
  V=[[tuple(map(int,x)) for x in t] for t in V];A=np.asarray(A,dtype=np.int64)
  D=list(map(len,U));inds=shapes(I['proof']['dual'],D);R=[]
  def run(S,pair):
      E,t,L,D,Q=project(A,V,S);sol=[linear_ext(E,t,D,k) for k in range(3)]
      ans=dict(indices=[r[:] for r in S],shape=D,base_rank=len(E.R),linear_candidates=[len(q) for q in sol],
               one_unrestricted_exception_excluded=not all(sol))
      if pair:
          N,W=enumer(E,t,D);ans['distinct_rank1_residues']=N;ans['exact_witnesses']=W
      return ans
  R.append(run(inds,True))
  # A single added coordinate per mode is cheap enough. Prefer support of
  # a second strong row to arbitrary dense enlargements.
  H=[]
  for k in range(3):
     for i in range(D[k]):
        if i in inds[k]:continue
        X=[v[:] for v in inds];X[k].append(i);X[k].sort()
        E,t,cols,ds,Q=project(A,V,X)
        H.append((sum(x*y*z for x,y,z in product(*[range(1)]*3)),prod(ds)-len(E.R),k,i))
  _,_,k,i=max(H);J=[v[:] for v in inds];J[k].append(i);J[k].sort()
  R.append(run(J,True))
  with out.open('x') as q:json.dump(dict(format=sh,ids=ids,rows=R,
      scope='Coordinate projections respecting the D13 exact tangent dual. A negative rank-one/second-rank-one test is a valid necessary obstruction before projection.'),q,indent=2);q.write('\n')
  for v in R:print(v,flush=True)
if __name__=='__main__':main()
