"""Reconstruct higher-dimensional exact rational fixed-A deformations with a candidate denominator family."""
from collections import defaultdict,Counter
from itertools import product,combinations
from pathlib import Path
from array import array
import json,time,sys
from flint import nmod_mat,fmpq_mpoly_ctx,fmpq
from F199_fixed_A_higher_order_lift import prepare
from F193_nine_column_exact_tangent_lift import jac_columns,rr
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod
from F40_cross_group_rank_substitution import cols
from F175_r45_independent_receiver_atlas import p

def enum(k,n):
    if not k:
       if not n:yield ()
       return
    for a in range(n+1):
       for x in enum(k-1,n-a):yield (a,*x)
def sub(a,b):
    v=tuple(i-j for i,j in zip(a,b,strict=True))
    return v if all(x>=0 for x in v) else None

def exact(q,T,D,nums):
    A,B,C=[q[j]*q[(j+1)%3]for j in range(3)];off=B+C
    A0=[[(i,x)for i,x in enumerate(U[0].entries())if x]for U in T];res={}
    for k,W in enumerate(A0):
       B0=[(i,x)for i in range(B)if (x:=nums[k*off+i])]
       C0=[(i,x)for i in range(C)if (x:=nums[k*off+B+i])]
       for (a,u),(b,v),(c,w) in product(W,B0,C0):
          key=(a*B+b)*C+c;res[key]=res.get(key,0)+u*v*w
    Sq=D*D
    for i,j,k in product(*map(range,q)):
       key=((i*q[1]+j)*B+j*q[2]+k)*C+k*q[0]+i
       res[key]=res.get(key,0)-Sq
    return not any(res.values()),len(res)

def solve_formal(nums,T,Jm,r,u,inv,prime,d,order):
    k=len(nums);A,B,C=d;n=len(T);off=B+C;NN=n*off
    Z=(0,)*k;K0=[tuple(int(i==j)for i in range(k))for j in range(k)]
    As=[[(i,rational_mod(x,prime))for i,x in enumerate(W[0].entries())if x]for W in T]
    true0=[x for W in T for P in W[1:]for x in P.entries()]
    def mk(U):
      return [(
          [(i,x)for i,x in enumerate(U[g*off:g*off+B])if x],
          [(i,x)for i,x in enumerate(U[g*off+B:(g+1)*off])if x]) for g in range(n)]
    Seq={Z:[rational_mod(w,prime)for w in true0]}|{c:[rational_mod(w,prime)for w in x]for c,x in zip(K0,nums,strict=True)}
    F={c:mk(Seq[c])for c in K0}
    for l in range(2,order+1):
      for key in enum(k,l):
         W=defaultdict(int)
         for a,S0 in F.items():
            b=sub(key,a)
            if b not in F:continue
            S1=F[b]
            for g,A0 in enumerate(As):
               for (x,u0),(y,v0),(z,w0) in product(A0,S0[g][0],S1[g][1]):
                  W[(x*B+y)*C+z]-=u0*v0*w0
         x=[0]*NN;sol=inv*nmod_mat(len(r),1,[W.get(j0,0)%prime for j0 in r],prime)
         for e,h in enumerate(u):x[h]=int(sol[e,0])
         Z0=defaultdict(int)
         for a,w in enumerate(x):
            if w:
               for h,b in Jm[a]:Z0[h]+=w*b
         if any((Z0[j]-W[j])%prime for j in set(Z0)|set(W)):return Seq,key
         Seq[key]=x;F[key]=mk(x)
    return Seq,None
def reconstruct_factored(Seq,Fs,prime,ctx,order):
    n=len(next(iter(Seq.values())));S={e:{j:w for j,w in enumerate(x)if w}for e,x in Seq.items()}
    for F in Fs:
       terms=[(tuple(map(int,e)),rational_mod(w,prime))for e,w in F.to_dict().items()]
       N={}
       for e,A in S.items():
          if not A:continue
          for b,w in terms:
             z=tuple(a+t for a,t in zip(e,b,strict=True))
             if sum(z)>order:continue
             D=N.setdefault(z,{})
             if w==1:
                 for j,v in A.items():D[j]=(D.get(j,0)+v)%prime
             else:
                 for j,v in A.items():D[j]=(D.get(j,0)+w*v)%prime
       S={e:{j:w for j,w in R.items() if w}for e,R in N.items() if R}
    T=[{}for _ in range(n)]
    for e,L in S.items():
       for j,v in L.items():T[j][e]=fmpq(str(rr(v,prime)))
    return [ctx.from_dict(D)for D in T]

def run(file,prime,tries):
    t0=time.perf_counter();J,T,d,I,VV,S,gg=prepare(file,prime);q=tuple(J['shape']);A,B,C=d;n=len(T);off=B+C
    label=Path(file).stem;f0=p/f'F216-{label}-right-inverse-{prime}.bin';f1=f0.with_suffix('.json')
    A0=json.loads(f1.read_text());u=A0['cols'];r=A0['rows'];D0=array('H'if prime<65536 else 'I')
    with f0.open('rb') as Q:D0.fromfile(Q,len(u)**2)
    inv=nmod_mat(len(u),len(u),D0.tolist(),prime);del D0
    v,JC=jac_columns(q,T);J0=[JC[i]for i in I];Jm=[[(i,rational_mod(x,prime))for i,x in U if rational_mod(x,prime)]for U in J0]
    dest=p/'F227-C411-COUPLED-SEVENTH-PARAMETER.json'
    D=json.loads(dest.read_text())['records']if dest.exists()else[]
    sign=[1,1,0,1,-1,-1,1]
    for order,subset in tries:
      k=len(subset);ids=[S[i]for i in subset];R=[cols(VV,[i]).entries()for i in ids]
      Seq,ob=solve_formal(R,T,Jm,r,u,inv,prime,d,order)
      print('formal',ids,'order',order,len(Seq),'obstacle',ob,'sec',time.perf_counter()-t0,flush=True)
      rec=dict(ids=ids,formal_order=order,first_obstruction=ob,formal_coeffs=len(Seq),surfaces=[])
      if not ob:
        ctx=fmpq_mpoly_ctx.get(tuple(f'x{i +1}'for i in range(k)));X=ctx.gens();F=[1+sign[j]*x for j,x in zip(subset,X,strict=True)]
        pol=ctx.constant(1)
        for A0 in F:pol*=A0
        Y={j:x for j,x in zip(subset,X,strict=True)}
        extra0=1+Y[6]+Y[6]*Y[0] if 6 in Y and 0 in Y else ctx.constant(1)
        extra1=1+Y[6]+Y[3] if 6 in Y and 3 in Y else ctx.constant(1)
        extra2=(extra1+Y[6]*Y[0]) if 0 in Y and 3 in Y and 6 in Y else extra1
        worlds=[F+[extra0,extra1],F+[extra0,extra2],F+[extra0+Y[6]*Y[3],extra1] if 3 in Y and 6 in Y else F+[extra0],F+[extra0*(extra1)+Y[6]*Y[0]*Y[3]] if 0 in Y and 3 in Y and 6 in Y else F]
        for Fs in worlds:
           Dz=ctx.constant(1)
           for f in Fs:Dz*=f
           try:W=reconstruct_factored(Seq,Fs,prime,ctx,order)
           except ValueError:continue
           print('trying denominator monomials',len(Dz.to_dict()),'num depth',max((max(map(sum, w.to_dict()))for w in W if w),default=0),flush=True)
           ok,count=exact(q,T,Dz,W)
           if not ok:continue
           # Match all parameter tangent vectors over Q at the origin.
           o=(0,)*k;records=[]
           for i,U0 in enumerate(R):
               e=tuple(int(j==i)for j in range(k));dx=Dz.to_dict().get(e,0)
               assert [P.to_dict().get(e,0)-dx*P.to_dict().get(o,0)for P in W]==U0
           a=dict(denominator=[[list(map(int,a)),str(v)]for a,v in Dz.to_dict().items()],checked_polynomial_tensor_entries=count,numerators=[[[list(map(int,x)),str(w)]for x,w in P.to_dict().items()]for P in W]);rec['surfaces'].append(a)
           print('exact verified dimension',k,'ids',ids,'denominator',str(Dz),'coeffs',count,flush=True);break
      D.append(rec)
      dest.write_text(json.dumps(dict(records=D,source=J['source'],seconds=time.perf_counter()-t0,scope='Known candidate denominators, modular formal series followed by exact rational polynomial tensor verification. Existence certified only for displayed families, no finite-order inferential claim. Fixed A and independently verified derivative vectors.'),separators=(',',':'))+chr(10))
if __name__=='__main__':
    run(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else 65521,[(int(x.split(':')[0]),list(map(int,x.split(':')[1].split(','))))for x in sys.argv[3:]]or [(9,[0,3,6])])
