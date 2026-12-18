"""Vector-wise rational reconstruction of the fixed-chart rank-13 witness."""
from fmm_a109_atom11_algebraic_reconstruction import *
def vector_candidates(v,M):
    d=len(v);L=[]
    # Stable zero and unit coordinates are rational immediately; treating them as
    # modular constraints would only spend reduction effort on known coordinates.
    keep=[j for j,x in enumerate(v) if abs(x)>1]
    if not keep:return [tuple(map(F,v))]
    F0=[v[k] for k in keep];n=len(F0);L.append(tuple(map(F,v)))
    q0=[rat(x,M) for x in v]
    if all(x is not None for x in q0):L.append(tuple(q0))
    for scale in [1,11]:
        B=[[scale]+[int(u%M) for u in F0]]
        for k in range(n):
           w=[0]*(n+1);w[k+1]=M;B.append(w)
        Q=lll(B)
        for q in Q:
           assert q[0]%scale==0
           a=q[0]//scale
           if not a%3:continue
           assert all((u-a*x)%M==0 for u,x in zip(q[1:],F0))
           W=list(map(F,v))
           for j,b in zip(keep,q[1:]):W[j]=F(b,a)
           L.append(tuple(W))
    return sorted(set(L),key=lambda w:(max(max(abs(x.numerator),x.denominator) for x in w),
           sum(max(abs(x.numerator),x.denominator) for x in w),w))
def check(v,A):
    E={}
    for t in v:
        for a,b,c in product(*[[(i,x) for i,x in enumerate(u) if x] for u in t]):
           m=(a[0],b[0],c[0]);E[m]=E.get(m,F(0))+a[1]*b[1]*c[1]
    return all(E.get(m,F(0))==int(A[m]) for m in product(*[range(n) for n in A.shape]))
def main():
  import sys
  src,pr,high,out=map(Path,sys.argv[1:]);sh,T=data(src);P=json.loads(pr.read_bytes());ids=next(y['ids'] for y in P['atoms'] if y['old_count']==11)
  U,A=mk_compact(T,ids);A=np.asarray(A,dtype=np.int64)
  Q=json.loads(high.read_bytes());M=Q['max_modulus'];V=Q['compact_factors']
  assert np.array_equal(tensor_mod([tuple(np.asarray(w,dtype=object) for w in t) for t in V],M),A.astype(object)%M)
  C=[];H=[]
  for t in V:
     R=[];Z=[]
     for v in t:
        y=vector_candidates(v,M);assert y
        R.append(y[0]);Z.append((lcm(*(x.denominator for x in y[0])),max(abs(x.numerator) for x in y[0])))
     C.append(tuple(R));H.append(Z)
  ans=check(C,A)
  r=dict(format=sh,ids=ids,modulus=M,common_denominator_and_height=H,exact_integer_or_rational_identity=ans,
       scope='Bounded vector-wise reconstruction in one fixed chart. A failed candidate is not a rank obstruction.')
  if ans:
     V=[tuple(mix(U[k],t[k]) for k in range(3)) for t in C]
     coeff=[]
     for z in V:
        P=[primitive(x)[1] for x in z];coeff.append(P[0]*P[1]*P[2])
     r['integral_terms']=sum(u.denominator==1 for u in coeff)
     r['denominator_histogram']=Counter(u.denominator for u in coeff)
     render(sh,V,out.with_name(out.stem+'-exact-atom.json'))
  with out.open('x') as q:json.dump(r,q,indent=2);q.write('\n')
  print(dict(modulus=M,exact=ans,max_denominator=max(v[0] for t in H for v in t)),flush=True)
if __name__=='__main__':main()
