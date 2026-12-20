"""Exact grouped A-moving chart anchored along a fixed-A rational subsystem."""
from itertools import product
from collections import defaultdict,Counter
from pathlib import Path
from array import array
import json,time,sys
from flint import nmod_mat,fmpq,fmpq_mpoly_ctx
from F242_grouped_A_moving_exact_curves import prepare
from F228_full_seven_box_chart import reconstruct_factored,sub
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod
from F175_r45_independent_receiver_atlas import p

def run(lift,cert,mover,attempt):
  tt=time.perf_counter();J,q,T,d,G,ig,Sc,base,H,V,JC,size=prepare(lift,65521);prime=65521;A,B,C=d;n=len(T);off=B+C;NN=len(JC)
  right=p/'F242-C411-GROUPED-A-RIGHT-INVERSE-65521.bin';jp=right.with_suffix('.json')
  D=json.loads(jp.read_text());u=D['cols'];r=D['rows'];D0=array('H')
  with right.open('rb') as f:D0.fromfile(f,len(u)**2)
  inv=nmod_mat(len(u),len(u),D0.tolist(),prime);del D0
  mod=lambda q:rational_mod(q,prime)
  JJ=[[(i,mod(x))for i,x in U if mod(x)]for U in JC]
  C0=json.loads(Path(cert).read_text())['records'][-1];F0=C0['surfaces'][0];den={tuple(a):mod(fmpq(w))for a,w in F0['denominator']};P=[{tuple(a):mod(fmpq(w))for a,w in U}for U in F0['numerators']];o=(0,)*7
  def fixed_axis(k):
      e=tuple(int(i==k)for i in range(7));dz=den.get(e,0)
      P0=[{tuple(a):fmpq(w)for a,w in U}for U in F0['numerators']]
      DD={tuple(a):fmpq(w)for a,w in F0['denominator']};z=DD.get(e,0)
      return [fmpq(0)]*size+[A0.get(e,0)-z*A0.get(o,0)for A0 in P0]
  Sc0=[mod(w)for w in Sc];C1=[mod(x)for x in base]
  def mk(U):
     S0=lambda a:[(i,x)for i,x in enumerate(a)if x]
     return [(S0(U[ig[g]*A:(ig[g]+1)*A]),S0(U[size+g*off:size+g*off+B]),S0(U[size+g*off+B:size+(g+1)*off])) for g in range(n)]
  def exact(D,U,ctx):
     R=defaultdict(lambda:ctx.constant(0));L=mk(U)
     for g,(X,Y,Z) in enumerate(L):
        for (i,u),(j,v),(k,w) in product(X,Y,Z):R[(i*B+j)*C+k]+=Sc[g]*u*v*w
     goal={((i*q[1]+j)*B+j*q[2]+k)*C+k*q[0]+i:D*D*D for i,j,k in product(*map(range,q))}
     return {k:w for k,w in R.items()if w}==goal,len(R)
  print('cached grouped Jacobian right inverse',len(u),time.perf_counter()-tt,flush=True)
  W=[]
  dest=p/f'F251-C411-A-MOVER-{mover}-JOINT-MULTIVAR-CHARTS.json'
  V0=json.loads((p/'F242-C411-GROUPED-A-MOVING-EXACT-CURVES.json').read_text())
  V1=next(v for v in V0['records']if v['tangent_id']==mover and v['exact_curve'])
  yy={i:mod(fmpq(w))for i,w in enumerate(V1['denominator'])if w};uy=[{i:mod(fmpq(w))for i,w in V}for V in V1['numerators']]
  for subset,caps in attempt:
    assert len(caps)==len(subset)+1
    k=len(caps);idx=list(subset);ids=[C0['ids'][a]for a in idx]+[mover]
    ctx=fmpq_mpoly_ctx.get(tuple(f'x{i+1}'for i in range(k)));XX=ctx.gens();y=XX[-1]
    variable={a:XX[j]for j,a in enumerate(idx)};zero=ctx.constant(0)
    x0=variable.get(0,zero);x3=variable.get(3,zero);x4=variable.get(4,zero);x5=variable.get(5,zero);x6=variable.get(6,zero)
    sg=[1,1,0,1,-1,-1,1]
    Fac=[1+sg[i]*X for i,X in zip(idx,XX[:-1],strict=True)]+[1-y,1+y]
    if 6 in variable:Fac+=[1+x6+x0*x6,1+x3+x6+x0*x6]
    if 3 in variable:Fac.append(1-x3)
    if 6 in variable:Fac.append(1-x6)
    if 4 in variable:Fac.append(1+x4+y)
    if 5 in variable:Fac.extend([1+x5,1-x5-y])
    o0=(0,)*k
    selected=[(tuple(a[j]for j in idx)+(0,),w)for a,w in den.items()if not any(a[j]for j in range(7)if j not in idx)]
    selected=[(a,w)for a,w in selected if any(a)]
    Pshort=[{tuple(a[j]for j in idx)+(0,):w for a,w in Q.items()if not any(a[j]for j in range(7)if j not in idx)}for Q in P]
    Seq={o0:C1};Fs={o0:mk(C1)};oneY=(0,)*(k-1)+(1,)
    ob=None;pl=0;al=0;Mix=[]
    for e in sorted(product(*(range(v+1)for v in caps)),key=lambda a:(sum(a),a)):
       if not any(e):continue
       if e[-1]==0:
          terms=[(w,Seq[d])for a,w in selected if (d:=sub(e,a))in Seq]
          C1r=[0]*size+[(Q.get(e,0)-sum(w*X[size+j]for w,X in terms))%prime for j,Q in enumerate(Pshort)]
          al+=1
       elif not any(e[:-1]):
          v=e[-1];terms=[(w,Seq[(0,)*(k-1)+(v-k0,)])for k0,w in yy.items()if 0<k0<=v]
          C1r=[(Q.get(v,0)-sum(w*X[j]for w,X in terms))%prime for j,Q in enumerate(uy)];al+=1
       else:
          W0=defaultdict(int)
          for a,H0 in [(o0,Fs[o0]),*Mix]:
             c=sub(e,a)
             if c is None:continue
             for b in product(*(range(v+1)for v in c)):
                if b not in Fs:continue
                h=sub(c,b)
                if h not in Fs:continue
                H1,H2=Fs[b],Fs[h]
                for g,V0 in enumerate(H0):
                   for (i,x),(j,y0),(k0,z) in product(V0[0],H1[g][1],H2[g][2]):W0[(i*B+j)*C+k0]-=Sc0[g]*x*y0*z
          C1r=[0]*NN;sol=inv*nmod_mat(len(r),1,[W0.get(i,0)%prime for i in r],prime)
          for i,h in enumerate(u):C1r[h]=int(sol[i,0])
          Z=defaultdict(int)
          for i,w in enumerate(C1r):
             if w:
                for h,b in JJ[i]:Z[h]+=w*b
          if any((Z[k]-W0[k])%prime for k in set(Z)|set(W0)):
             ob=e;break
          pl+=1
       Seq[e]=C1r;Fs[e]=mk(C1r)
       if any(C1r[:size]):Mix.append((e,Fs[e]))
    print('formal',ids,caps,'coeff',len(Seq),'ob',ob,'sec',time.perf_counter()-tt,flush=True)
    rec=dict(ids=ids,box=caps,count=len(Seq),pinned_slices=al,mixed_solutions=pl,first_obstruction=ob,surfaces=[])
    if not ob:
       D0=ctx.constant(1)
       for f in Fac:D0*=f
       try:U0=reconstruct_factored(Seq,Fac,prime,ctx,caps)
       except ValueError:U0=None
       if U0 is not None:
          ok,g=exact(D0,U0,ctx);rec['exact']=ok
          if ok:
            tests=[fixed_axis(i)for i in idx]+[H(mover)];orig=(0,)*len(caps)
            for i,V in enumerate(tests):
               e=tuple(int(j==i)for j in range(len(caps)));c=D0.to_dict().get(e,0)
               assert V==[Z.to_dict().get(e,0)-c*Z.to_dict().get(orig,0)for Z in U0]
            Q=dict(denominator=[[list(map(int,k)),str(w)]for k,w in D0.to_dict().items()],checked=g,numerators=[[[list(map(int,k)),str(w)]for k,w in Z.to_dict().items()]for Z in U0]);rec['surfaces'].append(Q)
            print('exact verified',ids,'N denominator',len(D0.to_dict()),'checked',g,'sec',time.perf_counter()-tt,flush=True)
    W.append(rec);dest.write_text(json.dumps(dict(records=W,source=J['source'],group_first_factor_count=len(G),scope='Grouped-A exact rational chart with the two coordinate slices pinned. Formal coefficient inference only, positive claims require exact multivariate tensor identities and matching derivatives.'),separators=(',',':'))+'\n')
if __name__=='__main__':run(sys.argv[1],sys.argv[2],int(sys.argv[3]),[(list(map(int,a.split(':')[0].split(','))),list(map(int,a.split(':')[1].split(','))))for a in sys.argv[4:]]or [([0,1,2],[2,2,1,4]),([0,3,6],[4,5,5,6]),([4,5],[4,5,5])])
