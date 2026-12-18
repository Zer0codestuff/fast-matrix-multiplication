"""Look for a small common algebraic number field for the fixed high-precision chart."""
from fmm_a105_fixed_chart_reconstruction import *
def dot(x,y):return sum(u*v for u,v in zip(x,y))
def grams(B):
    G=[];P=[];N=[]
    for i,x in enumerate(B):
       v=list(map(F,x));row=[]
       for j,y in enumerate(G):
          a=dot(x,y)/N[j];row.append(a)
          for k in range(len(x)):v[k]-=a*y[k]
       G.append(v);P.append(row);N.append(dot(v,v));assert N[-1]
    return P,N
def lll(B):
    try:
       from flint import fmpz_mat
       return [[int(v) for v in row] for row in fmpz_mat(B).lll().tolist()]
    except ImportError:
       pass
    B=[list(map(int,x)) for x in B]
    k=1;ct=0
    while k<len(B):
       ct+=1
       if ct>1000:raise RuntimeError('LLL budget')
       P,N=grams(B)
       for j in range(k-1,-1,-1):
          q=round(P[k][j])
          if q:
              B[k]=[u-q*v for u,v in zip(B[k],B[j])]
              P,N=grams(B)
       if N[k]>= (F(3,4)-P[k][k-1]**2)*N[k-1]:k+=1
       else:B[k],B[k-1]=B[k-1],B[k];k=max(1,k-1)
    return B
def relations(vals,M):
    n=len(vals);B=[[M]+[0]*(n-1)]
    for i,x in enumerate(vals[1:],1):
       z=[0]*n;z[0]=(-x)%M;z[i]=1;B.append(z)
    Q=lll(B)
    for z in Q:assert dot(z,vals)%M==0
    return sorted(Q,key=lambda v:(sum(x*x for x in v),sum(abs(x) for x in v)))
def trim0(v):
    v=list(v)
    while v and not v[-1]:v.pop()
    return tuple(v)
def absorb(v):
    g=gcd(*v);return tuple(x//g for x in v)
def turn(a,b,p):
    d=len(p)-1;R=[F(0)]*(2*d-1)
    for i,x in enumerate(a):
       for j,y in enumerate(b):R[i+j]+=x*y
    for i in range(len(R)-1,d-1,-1):
       t=R[i]/p[-1]
       if t:
          for k,x in enumerate(p):R[i-d+k]-=t*x
    return tuple(R[:d])
def exact(terms,A,p):
    d=len(p)-1;E={}
    for t in terms:
       for a,b,c in product(*[[(i,x) for i,x in enumerate(z) if any(x)] for z in t]):
           idx=(a[0],b[0],c[0]);f=turn(turn(a[1],b[1],p),c[1],p)
           e=E.setdefault(idx,[F(0)]*d)
           for i,x in enumerate(f):e[i]+=x
    for m in product(*[range(n) for n in A.shape]):
       z=E.get(m,[0]*d)
       if z[0]!=int(A[m]) or any(z[1:]):return False
    return True
def reconstruct(V,t,p,M,A):
    d=len(p)-1;B=[pow(int(t),k,M) for k in range(d)];H={};R=[]
    for term in V:
      W=[]
      for row in term:
       L=[]
       for y in row:
        y=int(y)%M
        if y not in H:
           z0=rat(y,M)
           if z0 is not None and abs(z0.numerator)<50000 and z0.denominator<50000:
              H[y]=(z0,)+(F(0),)*(d-1)
           else:
              v=next((x for x in relations([*B,y],M) if x[-1]%3),None)
              if v is None:return None
              H[y]=tuple(-F(x,v[-1]) for x in v[:-1])
        q=H[y]
        L.append(q)
       W.append(L)
      R.append(W)
    return R if exact(R,A,p) else None
def main():
  import sys
  src,pr,high,out=map(Path,sys.argv[1:]);sh,T=data(src);P=json.loads(pr.read_bytes());ids=next(y['ids'] for y in P['atoms'] if y['old_count']==11)
  U,A=mk_compact(T,ids);A=np.asarray(A,dtype=np.int64)
  Q=json.loads(high.read_bytes());M=Q['max_modulus'];V=Q['compact_factors']
  assert np.array_equal(tensor_mod([tuple(np.asarray(w,dtype=object) for w in t) for t in V],M),A.astype(object)%M)
  R=[];H=Counter();K=[]
  Z=sorted(set(x for t in V for w in t for x in w))
  for x in Z:
       q=rat(x,M)
       if q is None:H['no_height_symmetric_rational']+=1
       elif max(abs(q.numerator),q.denominator)<=200:H['rational_small']+=1
       else:H['rational_large']+=1
       if q is None or max(abs(q.numerator),q.denominator)>200:
           K.append(x)
  start=time.monotonic();n_test=0
  for t in K[:60]:
     if time.monotonic()-start>24:break
     n_test+=1
     v=[pow(t,k,M) for k in range(5)]
     for u in relations(v,M):
        if time.monotonic()-start>24:break
        p=trim0(absorb(u))
        if not (3<=len(p)<=5) or max(abs(k) for k in p)>25000:continue
        if p[-1]<0:p=tuple(-k for k in p)
        if dot(p,v[:len(p)])%M:continue
        z=dict(t_decimal=t,polynomial=p,positive=False)
        H0=reconstruct(V,t,p,M,A)
        if H0:
           z['positive']=True;z['exact_factors_qt']=[[[str(x) for x in w] for w in v] for u in H0 for v in u]
           R.append(z);break
        R.append(z)
     if R and R[-1]['positive']:break
  with out.open('x') as q:json.dump(dict(format=sh,ids=ids,modulus=M,scalar_classes=len(Z),scalar_reconstruction_hist=H,
      tested_nonsmall=n_test,candidate_polynomials=R,
      scope='Only a bounded small-number-field reconstruction search. Modular approximations are not exact decompositions.'),q,indent=2);q.write('\n')
  print(dict(modulus=M,classes=len(Z),hist=H,polynomials=len(R),exact=bool(R and R[-1]['positive'])),flush=True)
if __name__=='__main__':main()
