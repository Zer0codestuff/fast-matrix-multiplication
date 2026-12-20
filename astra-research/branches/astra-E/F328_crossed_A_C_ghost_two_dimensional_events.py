"""Simultaneous disjoint singleton/A-fixed/C-fixed drop events in a 2D hidden-input chart."""
from collections import defaultdict,Counter
from itertools import product,combinations,permutations
from fractions import Fraction
from flint import fmpq,fmpq_mat
from F299_stock_268_oblique_crop_completion import pull,boards,canonical,merge
from F304_stock_cropped_grouped_channels_before_fill import grouped
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys,null
from F176_full_tensor_nine_columns_cross_group import unpack
from compose_E20_exact_rectangular import pack
from F318_double_axis_crop_full_B_border_completion import put_exact
from F175_r45_independent_receiver_atlas import p
from F315_exact_three_group_ghost_graph_intersections import vsub,vadd,vmul,left,lin,colmat
import json,time,sys

def zeros(n):return [fmpq(0)]*n
def solve(M,y):
   h=lin(M,y);return (h,null(M))if h is not None else (None,None)
def cand(h,N):
   yield h
   R=N.transpose().tolist()
   for v in R:yield vadd(h,v)
   for a,b in combinations(R,2):yield vadd(h,vadd(a,b))
def rowzero(a,u):
   if not any(a):return fmpq(0)
   if u is None:return None
   j=next(i for i,w in enumerate(u)if w);x=-a[j]/u[j]
   return x if not any(vadd(a,vmul(x,u)))else None
def meet(a,u,b,v):
   L=[u or zeros(len(a)),vmul(-1,v)if v is not None else zeros(len(a))]
   t=lin(colmat(L),vsub(b,a))
   return None if t is None else vadd(a,vmul(t[0],L[0]))
def oneline(h):return [1,0]if h[1]else[0,1]
def pcoef(h,w):
   i=next(i for i,x in enumerate(h)if x);return w[i]/h[i]
def three_affine(A,B,C):
   for j,k,l in ((A,B,C),(A,C,B),(B,C,A)):
      a,e,u=j;b,f,v=k;c,g,w=l
      H=fmpq_mat([a,b])
      if not H.det():continue
      s,t=left(c,H.inv())
      L=[vmul(s,u)if u is not None else zeros(len(e)),vmul(t,v)if v is not None else zeros(len(e)),vmul(-1,w)if w is not None else zeros(len(e))]
      z=lin(colmat(L),vsub(g,vadd(vmul(s,e),vmul(t,f))))
      if z is None:return None
      return H.inv()*fmpq_mat([vadd(e,vmul(z[0],u))if u is not None else e,vadd(f,vmul(z[1],v))if v is not None else f])
   a,e,u=A;v0=e;L=u
   for b,f,v in (B,C):
      s=pcoef(a,b);z=meet(v0,L,vmul(1/s,f),vmul(1/s,v)if v is not None else None)
      if z is None:return None
      if L is None or v is None or fmpq_mat([L,v]).rank()>1:L=None
      v0=z
   return fmpq_mat([a,oneline(a)]).inv()*fmpq_mat([v0,zeros(len(e))])

def one_graph(D,A,B):
   a,e,u=A;b,f,v=B;H=fmpq_mat([a,b]);n=D.ncols()
   if not H.det():
      s=pcoef(a,b);c=meet(e,u,vmul(1/s,f),vmul(1/s,v)if v is not None else None)
      if c is None:return None
      z=oneline(a);return fmpq_mat([a,z]).inv()*fmpq_mat([c,left(z,D)])
   x=vsub(e,left(a,D));y=vsub(f,left(b,D))
   z=rowzero(x,u)
   if z is not None:return H.inv()*fmpq_mat([vadd(e,vmul(z,u))if u is not None else e,f])
   z=rowzero(y,v)
   if z is not None:return H.inv()*fmpq_mat([e,vadd(f,vmul(z,v))if v is not None else f])
   M=colmat([u or zeros(n),vmul(-1,y),vmul(-1,v)if v is not None else zeros(n)])
   t,N=solve(M,vmul(-1,x))
   if t is None:return None
   for w in cand(t,N):
      if w[1]:
         A0=vadd(e,vmul(w[0],u))if u is not None else e;B0=vadd(f,vmul(w[2]/w[1],v))if v is not None else f
         return H.inv()*fmpq_mat([A0,B0])
   return None
def two_graph(D,E,A):
   w,z,U=A;M=colmat((D-E).tolist()+([vmul(-1,U)]if U is not None else []))
   t,N=solve(M,vsub(z,left(w,E)));R=[]
   if t is not None:
      for h in cand(t,N):
         a=h[:2];b=vsub(w,a);H=fmpq_mat([a,b])
         if H.det():R.append(H.inv()*fmpq_mat([left(a,D),left(b,E)]));break
   R0=null((D-E).transpose())
   for h in R0.transpose().tolist():
      v0=left(h,D);H=fmpq_mat([h,w])
      if H.det():R.append(H.inv()*fmpq_mat([v0,z]))
      else:
         s=pcoef(h,w);u=vmul(s,v0)
         if meet(u,None,z,U)is not None:
            v=oneline(h);R.append(fmpq_mat([h,v]).inv()*fmpq_mat([v0,left(v,D)]))
   return R

def three_graph(A,B,C):
   R=[];M=colmat((A-C).tolist()+(B-C).tolist());N=null(M)
   if N.ncols():
      for xy in cand(zeros(4),N):
         a,b=xy[:2],xy[2:];H=fmpq_mat([a,b])
         if H.det():R.append(H.inv()*fmpq_mat([left(a,A),left(b,B)]));break
   for S,T,U in ((A,B,C),(A,C,B),(B,C,A)):
      for a in null((S-T).transpose()).transpose().tolist():
         b=oneline(a);H=fmpq_mat([a,b]);R.append(H.inv()*fmpq_mat([left(a,S),left(b,U)]))
   return R

def run(name):
   tt=time.perf_counter();q,T=get(name);q,U=pack(q,[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(V)if w}for V in W))for W in T]);X=unpack(q,U)
   b=next(R for R in boards(X,q,1,1)if R[1][0][0] and not any(R[1][0][1:]));Q,W,H,A=pull(X,q,1,1,b[1],b[2]);L,R=grouped(W,H[1],1,0);H0=fmpq_mat(R);I=ys(H0);assert len(I)==2
   RankH=cols(H0,I).tolist();V=[W0[1]for W0 in L];G=defaultdict(list);N=len(V[0])
   for pos,a in enumerate(L):
      for l in [0,2]:G[l,canonical(a[l])[0]].append(pos)
   E=[];centres=[]
   for i,w in enumerate(RankH):
      if any(w):E.append((1<<i,0,(w,vmul(-1,V[i]),None),('single',i)))
   for (l,s),J in G.items():
      for i,j in combinations(J,2):
         h=[RankH[i],RankH[j]];v=[V[i],V[j]];P=fmpq_mat(h)
         if P.rank()==2:
            F=-P.inv()*fmpq_mat(v);centres.append((F,(l,i,j)));E.append(((1<<i)|(1<<j),1,F,('graph',l,i,j)))
         elif P.rank()==1:
            if not any(h[0]):h=h[::-1];v=v[::-1]
            t=pcoef(*h);z=vsub(v[1],vmul(t,v[0]))
            if any(z):E.append(((1<<i)|(1<<j),0,(h[0],vmul(-1,v[0]),z),('line',l,i,j)))
   print('scout',len(L),'events',Counter(t[3][0]for t in E),'centres',len(centres),flush=True)
   C=Counter();seen=set();best=74;out=[];P=fmpq_mat(V);Z=cols(H0,I)
   def offer(F,tag):
      nonlocal best
      if F is None:return
      key=tuple(F.entries())
      if key in seen:return
      seen.add(key);C['checked exact fills']+=1;G0=(P+Z*F).tolist()
      W=[[a[0],b,a[2]]for a,b in zip(L,G0,strict=True)];S,n=merge(W)
      if len(S)<best:
         n=len(S);file=f'2x6x8_m{n}_Q_F328-crossed-ghost-events.txt.gz';h0=put_exact(Q,S,file);best=n
         rec=dict(rank=n,tag=tag,archive=file,raw_sha=h0,completion=[[str(w)for w in A]for A in F.tolist()],hidden_cols=I,gauge=[[str(w)for w in U]for U in A.tolist()]);out.append(rec);print('FOUND',rec,time.perf_counter()-tt,flush=True)
   for F,tag in centres:offer(F,tag)
   for X0,Y0,Z0 in combinations(E,3):
      m=[X0[0],Y0[0],Z0[0]]
      if (m[0]&m[1])or(m[0]&m[2])or(m[1]&m[2]):continue
      A0=[t[2]for t in (X0,Y0,Z0)if not t[1]];D0=[t[2]for t in (X0,Y0,Z0)if t[1]]
      j=len(D0);C[f'{j} graph trials']+=1
      ret=[three_affine(*A0)]if j==0 else [one_graph(*D0,*A0)]if j==1 else two_graph(*D0,*A0)if j==2 else three_graph(*D0)
      for F in ret:offer(F,[t[3]for t in (X0,Y0,Z0)])
   O=dict(archive=name,best=best,records=out,counts=C,event_counts=Counter(t[3][0]for t in E),seconds=time.perf_counter()-tt,
    scope='Selected strongest alpha=e0 exact hidden rank2 chart. Each tested rank-drop packet is either eliminating a singleton or coalescing a size-two proportional fixed A OR C group; exact triple-event incidence plus whole-pair centers. Does not cover overlapping packets, nonlinear basis shifts, or alternative gauges.')
   (p/'F328-ORLY85-CROSSED-A-C-THREE-GHOST-EVENTS.json').write_text(json.dumps(O,indent=2)+'\n');print(O,flush=True)
if __name__=='__main__':run(sys.argv[1])
