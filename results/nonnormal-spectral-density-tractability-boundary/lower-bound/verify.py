#!/usr/bin/env python3
import random,json,itertools
from math import prod
rng=random.Random(9261637)
counts={}
def ck(k,b,n=1):
    assert b,k
    counts[k]=counts.get(k,0)+n
# A monomial integer matrix is (destination, positive weight) per source column.
def cycle(n,R,L):
    scale=R*(1<<(8*L));tau_num=R
    return tuple(((j+1)%n,tau_num+((1<<(8*L))-1)*min(R,j,n-j)) for j in range(n)),scale

def iden(n): return tuple((j,1) for j in range(n))
def direct(A,B):return A+tuple((j+len(A),v)for j,v in B)
def adj(A):
    out=[None]*len(A)
    for i,(j,w) in enumerate(A):out[j]=(i,w)
    return tuple(out)
def mul(A,B):
    return tuple((A[j][0],w*A[j][1])for j,w in B)
def tr(A):return sum(w for j,(k,w) in enumerate(A)if j==k)
def apply(A,z):
    out=[0]*len(A)
    for i,(j,w) in enumerate(A):out[j]=w*z[i]
    return out

def words(L):
    for h in range(L+1):
        yield from itertools.product((0,1),repeat=h)
def wmat(B,w):
    A=iden(len(B));ops=(B,adj(B))
    for x in w:A=mul(ops[x],A)
    return A

def randomword(m):return tuple(rng.randrange(2) for _ in range(rng.randrange(m+1)))
def dot(x,y):return sum(a*b for a,b in zip(x,y))
for m,R in ((1,1),(1,3),(2,2),(2,5),(3,3),(4,7)):
    L=8*(R+4*m+1);p=2*L
    A,scale=cycle(2*L,R,L);C,_=cycle(L,R,L);B=direct(C,tuple(((j+1)%L,scale)for j in range(L)))
    ck('same_singular_multiset',sorted(w for j,w in A)==sorted(w for j,w in B),p)
    for X in (A,B):
      XT=adj(X);D1=mul(X,XT);D2=mul(XT,X)
      ck('commutator_diagonal',all(D1[i][0]==D2[i][0]==i for i in range(p)),p)
      ck('commutator_guard',all(R*abs(v1-v2)<=2*scale*scale for (_,v1),(_,v2) in zip(D1,D2)),p)
      ck('norm_one',max(w for _,w in X)==scale)
    for X,dim in ((A,2*L),(C,L)):
      w=prod(v for _,v in X)
      ck('cycle_radius_exact_power_upper',w*(1<<(8*L))<=scale**dim)
      ck('all_weights_positive',all(v>0 for _,v in X),dim)
      for j in (0,dim//3,dim-1):
        k=j;c=1
        for _ in range(dim):k,v=X[k];c*=v
        ck('literal_cycle_power',k==j and c==w)
      for j in range(1,R):ck('taper_log_product_guard',R*X[j][1]>=j*scale)
    W=list(words(4*m)) if m<=2 else [randomword(4*m) for _ in range(220)]
    W.extend([tuple([0,1]*i)for i in range(2*m+1)])
    for w in W:
      X=wmat(A,w);Y=wmat(B,w)
      ck('all_word_moments',tr(X)==tr(Y))
      if sum(1 if t==0 else -1 for t in w):ck('nonzero_shift_trace_zero',tr(X)==0 and tr(Y)==0)
      else:
        h=len(w);near=[i%(2*L) for i in range(-(R+h),R+h+1)];nearB=[i%L for i in range(-(R+h),R+h+1)]
        ck('literal_local_profile',all(X[i][1]==Y[j][1] for i,j in zip(near,nearB)),len(near))
    # At most 3 probes and 2 physical repeated blocks; exact raw Gram contractions.
    bcount=3;reps=2
    zs=[[[rng.randrange(-2,3)for _ in range(p)]for j in range(bcount)]for rr in range(reps)]
    for rep in range(16):
      v,w,v2,w2=(randomword(m) for _ in range(4));a,b,c,d=(rng.randrange(bcount)for _ in range(4))
      def linear_form(X,wa,wb,aa,bb):
        C1=mul(adj(wmat(X,wa)),wmat(X,wb))
        # z_aa^T C z_bb is a sum over source columns j.
        form={(aa*p+i,bb*p+j):wt for j,(i,wt) in enumerate(C1)}
        return C1,form
      covs=[];means=[]
      for X in (A,B):
        M,F=linear_form(X,v,w,a,b);N,G=linear_form(X,v2,w2,c,d)
        cov=sum(wt*(G.get((i,j),0)+G.get((j,i),0))for (i,j),wt in F.items())
        wick=(a==c and b==d)*tr(mul(M,adj(N)))+(a==d and b==c)*tr(mul(M,N))
        ck('raw_lift_covariance_Wick',cov==wick)
        mean=sum(wt for (i,j),wt in F.items()if i==j)
        ck('raw_lift_mean',mean==(a==b)*tr(M))
        covs.append(cov);means.append(mean)
        Wv=wmat(X,v);Ww=wmat(X,w)
        actual=sum(dot(apply(Wv,Z[a]),apply(Ww,Z[b]))for Z in zs)
        def rawcell(i,j):return sum(Z[i//p][i%p]*Z[j//p][j%p]for Z in zs)
        lifted=sum(wt*rawcell(i,j)for (i,j),wt in F.items())
        ck('literal_gram_linear_lift',actual==lifted,p)
      ck('matched_Gaussian_covariance',covs[0]==covs[1]);ck('matched_Gaussian_mean',means[0]==means[1])
for m in (1,2,8,64):
 for R in (1,3,64):
  L=8*(R+4*m+1);p=2*L;n=100*p**4*m**3;k=n//p
  ck('raw_Wishart_dimension_guard',k>=100*(p*m)**3)
  ck('dimension_padding_guard',(k*p)*2>=n)
print(json.dumps(dict(sorted(counts.items())),sort_keys=True,separators=(',',':')))
