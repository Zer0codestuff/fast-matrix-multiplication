"""Small univariate restrictions of a grouped-A chart with both pinned rational free-coordinate slices."""
from itertools import product
from collections import defaultdict,Counter
from pathlib import Path
from array import array
import json,time,sys
from flint import nmod_mat,fmpq,fmpq_poly,nmod_poly
from F242_grouped_A_moving_exact_curves import prepare
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod
from F253_pair_split_coordinate_pade import per_coordinate
from F175_r45_independent_receiver_atlas import p

def series(lift,N,paths):
  tt=time.perf_counter();J,q,T,d,G,ig,Sc,base,H,V,JC,size=prepare(lift,65521);prime=65521;A,B,C=d;n=len(T);off=B+C;NN=len(JC)
  right=p/'F242-C411-GROUPED-A-RIGHT-INVERSE-65521.bin';jp=right.with_suffix('.json')
  D=json.loads(jp.read_text());u=D['cols'];r=D['rows'];D0=array('H')
  with right.open('rb') as f:D0.fromfile(f,len(u)**2)
  inv=nmod_mat(len(u),len(u),D0.tolist(),prime);del D0
  mod=lambda q:rational_mod(q,prime)
  JJ=[[(i,mod(x))for i,x in U if mod(x)]for U in JC];Sc0=[mod(x)for x in Sc]
  C1=[mod(x)for x in base];frozen=sorted(set(range(NN))-set(u))
  Z=json.loads((p/'F228-C411-FULL-SEVEN-PARAMETER-EXACT-CHART.json').read_text());q0=next(r for r in reversed(Z['records'])if r['surfaces'])
  Z0=q0['surfaces'][0];Y0=json.loads((p/'F242-C411-GROUPED-A-MOVING-EXACT-CURVES.json').read_text())
  def mk(U):
     S0=lambda a:[(i,x)for i,x in enumerate(a)if x]
     return [(S0(U[ig[g]*A:(ig[g]+1)*A]),S0(U[size+g*off:size+g*off+B]),S0(U[size+g*off+B:size+(g+1)*off])) for g in range(n)]
  def exact(D,U):
     R=defaultdict(fmpq_poly);Ds=D**3
     for g,(X,Y,Z) in enumerate(mk(U)):
        for (i,u),(j,v),(k,w) in product(X,Y,Z):R[(i*B+j)*C+k]+=Sc[g]*u*v*w
     goal={((i*q[1]+j)*B+j*q[2]+k)*C+k*q[0]+i:Ds for i,j,k in product(*map(range,q))}
     return {k:w for k,w in R.items()if w}==goal,len(R)
  def pathpoly(z,c):
     D=defaultdict(int)
     for e,w in z:
        if any(e[i]and not a for i,a in enumerate(c)):continue
        ww=mod(fmpq(w))
        for b,k in zip(c,e,strict=True):ww=ww*pow(b,k,prime)%prime
        D[sum(e)]=(D[sum(e)]+ww)%prime
     return dict((i,w)for i,w in D.items()if w)
  def ps(N0,W):
     x=[]
     for j in range(N+1):x.append((N0.get(j,0)-sum(w*x[j-i]for i,w in W.items()if 0<i<=j))%prime)
     return x
  for a in paths:
     assert len(a)==10
     f=[0]*7;c=list(a[:7]);DD=pathpoly(Z0['denominator'],c)
     Q=[ps(pathpoly(x,c),DD)for x in Z0['numerators']]
     Q=[[mod(x)]+[0]*N for x in base[:size]]+Q
     Q=[list(x)for x in zip(*Q,strict=True)]
     for h,b in zip((161,177,182),a[7:],strict=True):
       if not b:continue
       y=next(r for r in Y0['records']if r['tangent_id']==h)
       D0={i:mod(fmpq(w))*pow(b,i,prime)%prime for i,w in enumerate(y['denominator'])if w}
       M=[ps({i:mod(fmpq(w))*pow(b,i,prime)%prime for i,w in W},D0)for W in y['numerators']]
       for j in range(NN):
         for k in range(1,N+1):Q[k][j]=(Q[k][j]+M[j][k])%prime
     assert Q[0]==C1
     Seq=[C1];Fs=[mk(C1)]
     bad=None
     for k in range(1,N+1):
       W0=defaultdict(int)
       for i in range(k):
         if i and not any(Z for Z,Y,X in Fs[i]):continue
         for j in range(k-i+1):
           h=k-i-j
           if j>=k or h>=k:continue
           for g in range(n):
             for (x,a0),(y,b0),(z,c0)in product(Fs[i][g][0],Fs[j][g][1],Fs[h][g][2]):W0[(x*B+y)*C+z]-=Sc0[g]*a0*b0*c0
       X=[0]*NN
       for i in frozen:
         w=Q[k][i]
         if not w:continue
         X[i]=w
         for t,v in JJ[i]:W0[t]-=w*v
       sol=inv*nmod_mat(len(r),1,[W0.get(i,0)%prime for i in r],prime)
       for i,h in enumerate(u):
          w=int(sol[i,0]);X[h]=w
          if w:
             for t,v in JJ[h]:W0[t]-=w*v
       if any(w%prime for w in W0.values()):bad=k;break
       Seq.append(X);Fs.append(mk(X))
     yield a,Seq,bad,(J,q,T,d,G,ig,Sc,base,H,V,JC,size)
from random import Random
from F228_full_seven_box_chart import enum
from flint import fmpq_mpoly_ctx
from F193_nine_column_exact_tangent_lift import rr
from F207_reconstruct_exact_nonlinear_rank63_curves import pv,cols0,rows0

def recover_line(Seq,prime,max_p,max_q):
    C={};R=[]
    N=len(Seq)-1
    for s in zip(*Seq,strict=True):
       if s in C:R.append(C[s]);continue
       if not any(s):z=((),(1,));C[s]=z;R.append(z);continue
       z=None
       for b in range(max_q+1):
         if b:
           M=nmod_mat([[s[k-j]for j in range(1,b+1)]+[(-s[k])%prime]for k in range(max(max_p+1,b),N+1)],prime)
           L,k=M.rref();ix=[next(j for j in range(b+1)if L[i,j])for i in range(k)]
           if b in ix or k<b:continue
           q=(1,)+tuple(int(L[j,b])for j in range(b))
         else:q=(1,)
         p=[sum(q[j]*s[k-j]for j in range(min(k,b)+1))%prime for k in range(max_p+1)]
         if any(sum(q[j]*s[k-j]for j in range(min(k,b)+1))%prime for k in range(max_p+1,N+1)):continue
         while p and not p[-1]:p.pop()
         z=(tuple(p),q);break
       if z is None: return None
       R.append(z);C[s]=z
    return R

def run(lift,inds,deg,n):
    t0=time.perf_counter();prime=65521;K=len(inds);rng=Random(261);m=[]
    L=list(enum(K,deg));count=len(L)+12
    for i in range(count):
       v=[rng.randrange(1,prime)for _ in range(K)];m.append([v[inds.index(j)]if j in inds else 0 for j in range(10)])
    O=[];dest=p/('F261-C411-FULL-SPARSE-CHART-'+''.join(map(str,inds))+'.json')
    for a,S,bad,meta in series(lift,n,m):
       if bad:
          print('formal failure',a,bad,flush=True);return
       W=recover_line(S,prime,deg,deg)
       if W is None:
          print('line degree insufficient',a,flush=True)
          continue
       O.append((tuple(a[j]for j in inds),W))
       if len(O)%10==0:print('usable',len(O),'need',len(L),time.perf_counter()-t0,flush=True)
    if len(O)<len(L):
       print('too few usable lines',len(O),len(L),flush=True);return
    J,q,T,d,G,ig,Sc,base,H,V,JC,size=meta;A,B,C=d;n0=len(T);off=B+C;NN=len(JC)
    AllDeg=[Counter((len(R[j][0])-1,len(R[j][1])-1)for v,R in O).most_common(1)[0][0]for j in range(NN)]
    ctx=fmpq_mpoly_ctx.get(tuple('x'+str(i+1)for i in range(K)));num=[{}for _ in range(NN)];den=[{}for _ in range(NN)]
    for k in range(deg+1):
       mon=list(enum(K,k));Lm=[]
       for a,R in O:
          u=[1]*len(mon)
          for j,b in enumerate(mon):
             for x,pow0 in zip(a,b,strict=True):
                if pow0:u[j]=u[j]*pow(x,pow0,prime)%prime
          Lm.append(u)
       selected=[j for j,D0 in enumerate(AllDeg)if max(D0)>=k]
       menu=defaultdict(list)
       for j in selected:
          pp,qq=AllDeg[j];z=tuple(i for i,(_,X)in enumerate(O)if (len(X[j][0])-1,len(X[j][1])-1)==(pp,qq))
          menu[z].append(j)
       for ix,js in menu.items():
          assert len(ix)>=len(mon),(len(ix),len(mon),k)
          M=nmod_mat([Lm[i]for i in ix],prime);R=pv(M.transpose());assert len(R)==len(mon)
          Inv=rows0(M,R,prime).inv();rr0=[ix[i]for i in R]
          for mode,NU in enumerate([num,den]):
             st=[j for j in js if AllDeg[j][mode]>=k]
             if not st:continue
             Y=nmod_mat([[O[i][1][j][mode][k]for j in st]for i in rr0],prime);C1=Inv*Y
             assert M*C1==nmod_mat([[O[i][1][j][mode][k]for j in st]for i in ix],prime)
             for l,j in enumerate(st):
               for i,e in enumerate(mon):
                 v=int(C1[i,l])
                 if v:NU[j][e]=fmpq(str(rr(v,prime)))
    U=[(ctx.from_dict(a),ctx.from_dict(b))for a,b in zip(num,den,strict=True)]
    zero=ctx.constant(0);one=ctx.constant(1);O0=(0,)*K
    U=[(a,b if b else one)for a,b in U]
    assert all(b.to_dict().get(O0,0)==1 for a,b in U)
    assert [a.to_dict().get(O0,0)for a,b in U]==base
    print('interpolation complete',Counter(AllDeg),time.perf_counter()-t0,flush=True)
    rhs={((i*q[1]+j)*B+j*q[2]+k)*C+k*q[0]+i for i,j,k in product(*map(range,q))}
    positions=defaultdict(list)
    S0=lambda U:[(i,x)for i,x in enumerate(U)if x[0]]
    for g in range(n0):
       a=S0(U[ig[g]*A:(ig[g]+1)*A]);b=S0(U[size+g*off:size+g*off+B]);c=S0(U[size+g*off+B:size+(g+1)*off])
       for (i,u),(j,v),(k,w)in product(a,b,c):
          positions[(i*B+j)*C+k].append((Sc[g]*u[0]*v[0]*w[0],u[1]*v[1]*w[1]))
    failed=[]
    for i in set(positions)|rhs:
       X=positions[i]+([(-one,one)] if i in rhs else [])
       D=one
       for a,b in X:D*=b//D.gcd(b)
       Z=sum((a*(D//b)for a,b in X),zero)
       if Z:failed.append([i,[[list(map(int,e)),str(w)]for e,w in Z.to_dict().items()]])
    deriv=[]
    for j,k in enumerate(inds):
       e=tuple(int(i==j)for i in range(K))
       deriv.append([[i,str(z)]for i,(a,b)in enumerate(U)if (z:=a.to_dict().get(e,0)-a.to_dict().get(O0,0)*b.to_dict().get(e,0))])
    ser=lambda b:[[list(map(int,e)),str(v)]for e,v in b.to_dict().items()]
    out=dict(axes=inds,interpolated_lines=len(O),residuals=failed,exact=not failed,checked=len(set(positions)|rhs),derivatives=deriv,numerators=[ser(a)for a,b in U],denominators=[ser(b)for a,b in U],source=J['source'],seconds=time.perf_counter()-t0,scope='Polynomial coefficients reconstructed from normalized finite field diagonal Padé, followed by exact rational cleared-coefficient tests independently per tensor row.')
    print('exact',not failed,'checked',out['checked'],'bad',len(failed),time.perf_counter()-t0,flush=True)
    dest.write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':run(sys.argv[1],list(map(int,sys.argv[2].split(','))),int(sys.argv[3]),int(sys.argv[4]))
