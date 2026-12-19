"""Reconstruct and exactly verify overlapping nonlinear two-parameter FMM deformations."""
from collections import defaultdict,Counter
from itertools import product
from pathlib import Path
from fractions import Fraction
import json,time,sys
from flint import nmod_mat
from F199_fixed_A_higher_order_lift import prepare
from F193_nine_column_exact_tangent_lift import jac_columns,rr
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod,rows0,cols0,pv
from F175_r45_independent_receiver_atlas import p
from F40_cross_group_rank_substitution import cols
from array import array

def pairs(k):
    return [(i,j-i)for j in range(k+1)for i in range(j+1)]
def sub(x,y):
    if x[0]<y[0]or x[1]<y[1]:return None
    return (x[0]-y[0],x[1]-y[1])
def approx(S,prime,order,max_d=4,max_n=5):
    n=len(S[(0,0)])
    idx=sorted(range(n),key=lambda j:-sum(1 for L in S.values()if L[j]))[:128]
    if all(not any(V)for k,V in S.items()if sum(k)>max_n):
       try:return {(0,0):Fraction(1)},[{k:rr(V[i],prime)for k,V in S.items()if V[i]}for i in range(n)]
       except ValueError:pass
    for b in range(1,max_d+1):
       mon=pairs(b)[1:];m=len(mon)
       for a in range(1,max_n+1):
         if a>=order:continue
         L=[];R=[]
         for e in pairs(order):
            if sum(e)<=a:continue
            u=[S.get(sub(e,f))for f in mon];w=S[e]
            for i in idx:
               row=[z[i] if z is not None else 0 for z in u]
               if not any(row)and not w[i]:continue
               L.append(row);R.append(-w[i]%prime)
         if not L:continue
         M=nmod_mat([x+[y]for x,y in zip(L,R,strict=True)],prime);Q,r=M.rref()
         U0=[next(j for j in range(m+1)if Q[i,j])for i in range(r)]
         if m in U0:continue
         if len(U0)<m:continue # choose only a determined denominator, not arbitrary zero free vars
         d=[1]+[int(Q[i,m])for i in range(m)];mon0=[(0,0)]+mon
         num=[]
         for e in pairs(order):
            w=[(z,S[sub(e,f)])for z,f in zip(d,mon0,strict=True)if z and sub(e,f)in S]
            y=[sum(z*v[i]for z,v in w)%prime for i in range(n)]
            if sum(e)>a:
               if any(y):break
            else:num.append((e,y))
         else:
            try:
               D={k:rr(w,prime)for k,w in zip(mon0,d,strict=True)if w};U=[{}for _ in range(n)]
               for k,V in num:
                  for j,w in enumerate(V):
                     if w:U[j][k]=rr(w,prime)
            except ValueError:continue
            return D,U
    return None

def exact(q,T,D,nums):
    A,B,C=[q[j]*q[(j+1)%3]for j in range(3)];off=B+C
    A0=[[(i,Fraction(str(w)))for i,w in enumerate(U[0].entries())if w]for U in T];res=defaultdict(Fraction)
    for k,W in enumerate(A0):
       B0=[(i,x)for i in range(B)if (x:=nums[k*off+i])]
       C0=[(i,x)for i in range(C)if (x:=nums[k*off+B+i])]
       for (a,u),(b,v),(c,w) in product(W,B0,C0):
          key=(a*B+b)*C+c
          for ((xi,xj),s),((yi,yj),t)in product(v.items(),w.items()):res[key,xi+yi,xj+yj]+=u*s*t
    Sq=defaultdict(Fraction)
    for ((xi,xj),s),((yi,yj),t)in product(D.items(),repeat=2):Sq[xi+yi,xj+yj]+=s*t
    for i,j,k in product(*map(range,q)):
       key=((i*q[1]+j)*B+j*q[2]+k)*C+k*q[0]+i
       for (a,b),c in Sq.items():res[key,a,b]-=c
    return not any(res.values()),len(res)

def run(file,prime,order,choices):
    t0=time.perf_counter();J,T,d,I,VV,S,gg=prepare(file,prime);q=tuple(J['shape']);A,B,C=d;n=len(T);off=B+C
    v,JC=jac_columns(q,T);J0=[JC[i]for i in I];NN=len(J0)
    L=nmod_mat(v,NN,prime);Jm=[]
    for j,U in enumerate(J0):
       Z=[]
       for i,x in U:
          w=rational_mod(x,prime);L[i,j]=w
          if w:Z.append((i,w))
       Jm.append(Z)
    label=Path(file).stem
    f0=p/f'F216-{label}-right-inverse-{prime}.bin';f1=f0.with_suffix('.json')
    if f0.exists() and f1.exists():
       A0=json.loads(f1.read_text());u=A0['cols'];r=A0['rows'];D0=array('H'if prime<65536 else 'I')
       with f0.open('rb') as Q:D0.fromfile(Q,len(u)**2)
       assert len(u)==len(r)==NN-VV.ncols()
       inv=nmod_mat(len(u),len(u),D0.tolist(),prime);del D0,L
    else:
       u=pv(L);V=cols0(L,u,prime);r=pv(V.transpose());assert len(u)==len(r)==NN-VV.ncols()
       inv=rows0(V,r,prime).inv();del L,V
       if len(u)>2000:
          with f0.open('wb') as Q:
             for i in range(len(u)):array('H'if prime<65536 else 'I',[int(inv[i,j])for j in range(len(u))]).tofile(Q)
          f1.write_text(json.dumps(dict(cols=u,rows=r,prime=prime,source=J['source']),separators=(',',':'))+'\n')
    print('right inverse built',len(u),time.perf_counter()-t0,flush=True)
    As=[[(i,rational_mod(x,prime))for i,x in enumerate(W[0].entries())if x]for W in T]
    base=[rational_mod(x,prime)for W in T for P in W[1:]for x in P.entries()]
    def mk(U):
      return [(
          [(i,x)for i,x in enumerate(U[g*off:g*off+B])if x],
          [(i,x)for i,x in enumerate(U[g*off+B:(g+1)*off])if x]) for g in range(n)]
    OO=[]
    for a0,b0 in choices:
       i,j=S[a0],S[b0];s1=[rational_mod(w,prime)for w in cols(VV,[i]).entries()];s2=[rational_mod(w,prime)for w in cols(VV,[j]).entries()]
       Seq={(0,0):base,(1,0):s1,(0,1):s2};F={(1,0):mk(s1),(0,1):mk(s2)};ob=None
       for key in pairs(order)[3:]:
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
         Z=defaultdict(int)
         for a,w in enumerate(x):
            if w:
               for h,b in Jm[a]:Z[h]+=w*b
         if any((Z[k]-W[k])%prime for k in set(Z)|set(W)):
            ob=key;break
         Seq[key]=x;F[key]=mk(x)
       rec=dict(ids=[i,j],formal_coefficients=len(Seq),first_modular_failure=ob)
       if not ob:
          D0=approx(Seq,prime,order)
          if D0:
             den,W=D0;ok,nz=exact(q,T,den,W);rec.update(verified_exact=ok,tensor_coeffs_checked=nz)
             if ok:rec.update(denominator=[[a,b,str(x)]for (a,b),x in den.items()],numerators=[[[a,b,str(x)]for (a,b),x in U.items()]for U in W])
       OO.append(rec);print({a:b if a!='numerators'else len(b)for a,b in rec.items()},time.perf_counter()-t0,flush=True)
       (p/f'F216-EXACT-BIVARIATE-SURFACES-{Path(file).stem}.json').write_text(json.dumps(dict(records=OO,source=J['source'],prime=prime,seconds=time.perf_counter()-t0,scope='Formal bivariate directions in fixed-A chart and finite-degree rational reconstruction. Positive only if every polynomial tensor coefficient over Q agrees after common denominators. No rank breakthrough or degree claim beyond provided surfaces.'),separators=(',',':'))+chr(10))
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else 65521,int(sys.argv[3])if len(sys.argv)>3 else 8,[tuple(map(int,a.split(',')))for a in sys.argv[4:]]or [(1,2),(0,3),(4,5),(5,6),(0,6)])
