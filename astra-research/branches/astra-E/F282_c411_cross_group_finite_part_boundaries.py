"""Finite projective and grouped Laurent limit tests on the exact c411 ten-parameter chart."""
from collections import defaultdict,Counter
from itertools import product,combinations
from fractions import Fraction
from random import Random
from math import comb
from pathlib import Path
import json,time,sys
from flint import fmpq,fmpq_poly,fmpq_mat,fmpq_mpoly_ctx,nmod_mat
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack
from F40_cross_group_rank_substitution import cols,rows,ys
from F68_block_channel_transfer_scout import check_q
from F04_materialize_grouped_outer import put
from compose_E20_exact_rectangular import pack
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod
from F175_r45_independent_receiver_atlas import p
from five_cut_transport import ROOT

def run(cert,count,corners):
 tt=time.perf_counter();J=json.load(open(cert));assert J['exact'];q,V=exported(ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'/J['source']);T=unpack(q,V)
 dim=len(J['axes']);dd=[q[j]*q[(j+1)%3]for j in range(3)];A,B,C=dd;n=len(T);off=B+C
 ctx=fmpq_mpoly_ctx.get(tuple('x'+str(i+1)for i in range(dim)));z=(0,)*dim
 cv=lambda a:tuple((tuple(e),fmpq(w))for e,w in a)
 NUM=[cv(a)for a in J['numerators']];DEN=[cv(a)for a in J['denominators']];QQ=list(dict.fromkeys([*NUM,*DEN]));ix={a:i for i,a in enumerate(QQ)};PT=[(ix[a],ix[b])for a,b in zip(NUM,DEN,strict=True)]
 F=[]
 for item in set(DEN):
    for g,k in ctx.from_dict(dict(item)).factor()[1]:
       g/=g.to_dict()[z];F.append(tuple(sorted((tuple(map(int,a)),w)for a,w in g.to_dict().items())))
 F=list(dict.fromkeys(F));F.sort(key=lambda t:(len(t),tuple((e,str(w))for e,w in t)))
 G={};S=[];g0=[]
 for i,X in enumerate(T):
    A0=X[0].entries();s=next(w for w in A0 if w);Y=tuple(w/s for w in A0)
    G.setdefault(Y,[]).append(i);S.append(s)
 GG=list(G.values());ig={i:g for g,L in enumerate(GG)for i in L};sz=A*len(GG)
 G0=[]
 for j in range(3):
    a,b=[i for i in range(3)if i!=j];Z=fmpq_mat(dd[a]*dd[b],dd[j])
    for i,k,l in product(*map(range,q)):
       L=(i*q[1]+k,k*q[2]+l,l*q[0]+i);Z[L[a]*dd[b]+L[b],L[j]]=1
    G0.append(Z)
 def val(M,X):
    s=fmpq(0)
    for e,w in M:
       for j,k in enumerate(e):
          if k:w*=X[j]**int(k)
       s+=w
    return s
 def rest(M,X,sl):
    f=fmpq_poly()
    for e,w in M:
       for j,k in enumerate(e):
          if k and not sl[j]:w*=X[j]**int(k)
       if not w:continue
       b=fmpq_poly([w])
       for j,k in enumerate(e):
          if k and sl[j]:b*=fmpq_poly([X[j],sl[j]])**int(k)
       f+=b
    return f
 def vp(W):return next(i for i,w in enumerate(W.coeffs())if w)
 def order(N,D):
    if not N:return None
    a,b=vp(N),vp(D)
    return (a-b,N[a],D[b],N,D)
 def series(L,N0=12):
    if L is None:return {}
    e,a,b,U,V=L;u,v=vp(U),vp(V);R=[]
    for i in range(N0+1):
       R.append((U[u+i]-sum(V[v+j]*R[i-j]for j in range(1,i+1)))/b)
    return {e+i:w for i,w in enumerate(R)if w}
 rng=Random(278)
 pool=tuple(map(fmpq,('-3','-2','-1','-1/2','0','1/2','1','2','3')))
 sites=[];seen=set()
 def offer(P0,need):
    zero=tuple(i for i,C in enumerate(F)if not val(C,P0))
    if not set(need)<=set(zero):return False
    if tuple(P0)in seen:return False
    seen.add(tuple(P0));sites.append((tuple(P0),zero));return True
 for j,Q in enumerate(F):
    i=next(i for i in range(dim)if max(e[i]for e,w in Q)==1);n0=0
    for z0 in range(count*10):
       X=[fmpq(0)]*dim if not z0 else [rng.choice(pool)for _ in range(dim)]
       X[i]=0;u=val(Q,X);X[i]=1;v=val(Q,X)-u
       if not v:continue
       X[i]=-u/v
       if offer(X,(j,)):n0+=1
       if n0>=count:break
 if corners:
   for j,k in combinations(range(len(F)),2):
    Q,R=F[j],F[k];js=[i for i in range(dim)if any(e[i]for e,w in Q)];ks=[i for i in range(dim)if any(e[i]for e,w in R)]
    n0=0
    for b0 in range(corners*5):
       i,l=rng.choice([(i,l)for i in js for l in ks if i!=l]or [(js[0],(js[0]+1)%dim)]);X=[rng.choice(pool)for _ in range(dim)]
       def data(A0):
          W=[]
          for x,y in product(range(2),repeat=2):X[i],X[l]=x,y;W.append(val(A0,X))
          a,b,c,d=W;return a,c-a,b-a,d-c-b+a
       a,b,c,d=data(Q);e,f,g,h=data(R)
       X0=fmpq_poly([a,b]);Y0=fmpq_poly([c,d]);X1=fmpq_poly([e,f]);Y1=fmpq_poly([g,h])
       Z=X0*Y1-X1*Y0
       for x in ([fmpq(0),fmpq(1)]if not Z else [u for u,k in Z.roots()]):
          y0,y1=Y0(x),Y1(x);w0,w1=X0(x),X1(x)
          if y0:x1=-w0/y0
          elif y1:x1=-w1/y1
          elif not w0 and not w1:x1=fmpq(0)
          else:continue
          X[i],X[l]=x,x1
          if offer(X,[j,k]):n0+=1
       if n0>=corners:break
 def physical(V,r0,kind):
    W=[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(U)if w}for U in L))for L in V if all(any(U)for U in L)]
    Q,Z=pack(q,W);assert check_q(Q,unpack(Q,Z));n=len(Z)
    assert n==r0
    if n<63:
       fn=f'3x3x9_m{n}_Q_F282-{kind}.txt.gz';h=put(p/fn,Q,n,iter(Z));return dict(archive=fn,raw_sha=h)
    return {}
 best=63;stats=Counter();rw=[];big=Counter()
 for tag,(X,zero)in enumerate(sites):
    S0=[rng.choice((1,2,-1))for _ in range(dim)];LP=[rest(A0,X,S0)for A0 in QQ]
    if any(not LP[b]for a,b in PT):stats['path lives on pole']+=1;continue
    V0=[order(LP[a],LP[b])for a,b in PT]
    H=[];data=[];Aord=[]
    for i in range(n):
       s0=sz+i*off
       U=[V0[ig[i]*A:(ig[i]+1)*A],V0[s0:s0+B],V0[s0+B:s0+off]]
       ks=[min(v[0]for v in R if v is not None)if any(R)else 100 for R in U]
       Aord.append(ks[0]);H.append([[c[1]/c[2]if c is not None and c[0]==k else fmpq(0)for c in R]for R,k in zip(U,ks,strict=True)]);data.append(U)
    paths=[]
    for j in range(0):
       a,b=[i for i in range(3)if i!=j];Y=[[U[a][x]*U[b][y]for U in H]for x,y in product(range(dd[a]),range(dd[b]))]
       try:
          p0=65521;M=nmod_mat(len(Y),n,[rational_mod(w,p0)for L in Y for w in L],p0)
          r=M.rank();big[j,r]+=1
          if r>=best:continue
          M=nmod_mat(len(Y),n+dd[j],[rational_mod(w,p0)for L,R in zip(Y,G0[j].tolist(),strict=True)for w in L+R],p0)
          if M.rank()>r:continue
       except ValueError:pass
       M=fmpq_mat(Y);ix0=ys(M);E=cols(M,ix0);ix1=ys(E.transpose());K=rows(E,ix1).inv()*rows(G0[j],ix1)
       if E*K!=G0[j]:continue
       O=[H[g][:]for g in ix0]
       for i,r in enumerate(K.tolist()):O[i][j]=r
       rr0=sum(all(any(V)for V in W)for W in O)
       ev=dict(poses=tag,poles=zero,point=list(map(str,X)),receiver_leg=j,rank=rr0)
       ev.update(physical(O,rr0,'primitive-'+str(tag)))
       best=min(best,rr0);paths.append(ev)
    Poles=0;recs=[];failed=False;opts=[]
    for G in GG:
       ag=Aord[G[0]]
       if ag==100:
          failed=True;break
       W=defaultdict(fmpq);pad=16
       L1=[[series(y,pad)for y in data[i][1]]for i in G];L2=[[series(y,pad)for y in data[i][2]]for i in G]
       for ii,g in enumerate(G):
          for j,k in product(range(B),range(C)):
             A1,A2=L1[ii][j],L2[ii][k]
             for u,w in A1.items():
                lo=min(A2,default=10)
                if u+lo+ag>0:continue
                for v,c0 in A2.items():
                   e=u+v+ag
                   if e<=0:W[j,k,e]+=S[g]*w*c0
       pol=max((max(0,-e)for (j,k,e),w in W.items()if w),default=0);Poles+=bool(pol)
       Araw=[series(x,pad)for x in data[G[0]][0]]
       AA=[[W0.get(ag+i,0)for W0 in Araw]for i in range(pol+1)];M={i:fmpq_mat(B,C,[W.get((j,k,-i),0)for j,k in product(range(B),range(C))])for i in range(pol+1)}
       C0={fmpq(0)}
       if pol:
          for a,b in zip(AA[0],AA[1],strict=True):
             if a:C0.add(-b/a)
       local=[]
       for s in sorted(C0):
          Z=defaultdict(lambda:fmpq_mat(B,C))
          for i in range(pol+1):
             W0=AA[i]if not i else [a+s*b for a,b in zip(AA[i],AA[i-1],strict=True)]
             if not any(W0):continue
             a=next(w for w in W0 if w);Y=tuple(w/a for w in W0)
             L=fmpq_mat(M[i])
             for k in range(i+1,pol+1):L+=(-s)**(k-i)*M[k]
             if L:Z[Y]+=a*L
          local.append((s,{X:M for X,M in Z.items()if M}))
       opts.append(local)
    if not failed:
       S0=defaultdict(lambda:fmpq_mat(B,C));se0=[]
       for O in opts:
          l=next(i for i,(s,U)in enumerate(O)if not s);se0.append(l)
          for x,V in O[l][1].items():S0[x]+=V
       r0=sum(M.rank()for M in S0.values());old=r0
       if r0<=72:
          for pass0 in range(3):
             caught=False
             for i,O in enumerate(opts):
                c=se0[i];V0=O[c][1];best0=None
                for j,(s,W0)in enumerate(O):
                   if j==c:continue
                   rays=set(W0)|set(V0);D0={}
                   for k in rays:
                      x=fmpq_mat(S0[k])
                      if k in V0:x-=V0[k]
                      if k in W0:x+=W0[k]
                      D0[k]=x
                   gain=sum(D0[k].rank()-S0[k].rank()for k in rays)
                   if gain<0 and (best0 is None or gain<best0[0]):best0=(gain,j,D0)
                if best0:
                   gain,j,W0=best0;S0.update(W0);r0+=gain;se0[i]=j;caught=True
             if not caught:break
       stats['finite part rank '+str(r0)]+=1
       if r0<best:
          recs=[]
          for A1,D0 in S0.items():
             cr=ys(D0)
             if not cr:continue
             M=cols(D0,cr);rc=ys(M.transpose());D1=rows(M,rc).inv()*rows(D0,rc);assert M*D1==D0
             recs.extend([list(A1),[M[u,j]for u in range(B)],[D1[j,u]for u in range(C)]]for j in range(len(cr)))
          assert len(recs)==r0
          ev=dict(poses=tag,poles=zero,point=list(map(str,X)),pre_grouped=old,group_limit_rank=len(recs),rescale=[str(O[j][0])for O,j in zip(opts,se0,strict=True)])
          ev.update(physical(recs,len(recs),'finite-part-'+str(tag)))
          best=r0;paths.append(ev)
    if paths:rw.extend(paths);print('limit recoveries',paths,flush=True)
    stats['genuine poles in '+str(Poles)+' groups']+=1
    if tag%25==0:print('pilot',tag+1,'of',len(sites),'best',best,time.perf_counter()-tt,flush=True)
    if tag%25==0 or tag+1==len(sites):
      C0=dict(source=J['source'],poses=len(sites),scanned=tag+1,scouts=[[a,b,n]for (a,b),n in big.items()],stats=stats,exact_recoveries=rw,best=best,seconds=time.perf_counter()-tt,scope='Finite exact Laurent constant-part grouping and scale optimization across original A groups; no claim about all points or general redistribution.')
      (p/f'F282-C411-TEN-CHART-EXACT-BOUNDARY-{count}-{corners}.json').write_text(json.dumps(C0,indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
