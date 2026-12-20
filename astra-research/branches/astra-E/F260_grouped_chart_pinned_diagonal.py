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

def run(lift,N,paths):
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
  R=[]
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
     out=dict(slopes=a,first_formal_failure=bad,order=len(Seq)-1)
     if not bad:
       V0,W0=per_coordinate(Seq,prime,14,15);out['reconstruction']=W0
       if V0:
          D0,U0=V0;ok,nz=exact(D0,U0);out.update(exact=ok,checked=nz,denominator_factors=[[str(f),int(k)]for f,k in D0.factor()[1]])
          if ok:out.update(denominator=[str(w)for w in D0.coeffs()],numerators=[[[i,str(w)]for i,w in enumerate(P.coeffs())if w]for P in U0])
       else:
          ifac=Counter();ip=Counter();mods0={}
          for X0 in zip(*Seq,strict=True):
             if X0 in mods0:continue
             mods0[X0]=1
             if not any(X0):continue
             for b in range(15):
                a0=min(12,N-b-4)
                if a0<1:break
                M=nmod_mat([[X0[k-j]for j in range(1,b+1)]+[(-X0[k])%prime]for k in range(max(a0+1,b),N+1)],prime)
                Q0,d0=M.rref();J0=[next(j for j in range(b+1)if Q0[i,j])for i in range(d0)]
                if b in J0 or d0<b:continue
                q0=nmod_poly([1]+[int(Q0[j,b])for j in range(b)],prime);K0=q0.factor()[1]
                for F0,m in K0:ifac[tuple(map(int,F0.coeffs()))]=max(ifac[tuple(map(int,F0.coeffs()))],m)
                ip[b]+=1;break
          out.update(mod_factors=[[list(k),v]for k,v in ifac.items()],mod_den_degs=ip)
     R.append(out)
     print({a:b for a,b in out.items()if a not in ['denominator','numerators']},time.perf_counter()-tt,flush=True)
     (p/'F260-C411-PINNED-COMBINATION-DIAGONALS.json').write_text(json.dumps(dict(records=R,source=J['source'],scope='Exact rational univariate slices when reconstructed; no claim that simultaneous directions integrate based on diagonals alone.'),separators=(',',':'))+'\n')
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),[list(map(int,p.split(',')))for p in sys.argv[3:]])
