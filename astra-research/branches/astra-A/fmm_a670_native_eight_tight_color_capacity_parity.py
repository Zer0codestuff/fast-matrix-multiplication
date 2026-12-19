"""Finite exact compressed color-count optimization from complementary projectors."""
import json,itertools,collections,time
from fmm_a669_native_eight_tight_exterior_projector_atoms import C,T0,makemacro,compute,tword,kword,add,rem,rank,xi,xsum,basis,kernel,solve,board,R,Q

def screen(T,di,dj,c,p,r,cap,deadline):
 A,_,_=compute(T,di,dj,p,r,0,deadline,c)
 B,_,_=compute([(y,b,x)for x,b,y in T],dj,di,c-1-p,r,0,deadline,c)
 G,X,Y,J=board(T,di,dj,c,p);assert len(G)==r
 n=(1<<c)-1;full=(1<<n)-1;wt=c*di*dj
 TT=0;Ty=[0]*dj;Tx=[0]*di
 for a,b,y in T:
  TT^=tword(a,b,y,di,dj,c)
  for t in xi(y):Ty[t]^=kword(b,a,di)
  for t in xi(a):Tx[t]^=kword(b,y,dj)
 mc={};DU={};DW={};TU={};TW={};W={};m=None
 for b in range(1,n+1):
  rows=[sum(1<<J[q|(1<<j)]for j in xi(b&~q))for q in X]
  P0={};P1=[]
  for w in rows:
   if add(P0,w,1<<len(P1)) is None:P1.append(w)
  O=[solve(P0,w)for w in rows];assert None not in O
  m=len(P1);assert m in (2,3)
  Lev=[];DU[b]=[];DW[b]=[];TU[b]=[];TW[b]=[]
  for u in B[b]:
   V=[sum(u<<(di*q)for q,k in enumerate(O)if k>>j&1)for j in range(m)]
   Z=[solve(G,q)for q in V];assert None not in Z
   Lev.append(Z);DU[b].extend(V);TU[b].append(kword(b,u,di))
  R=[[sum(w<<(dj*j)for j in xi(y))for y in P1]for w in A[b]]
  for w,V in zip(A[b],R):DW[b].extend(V);TW[b].append(kword(b,w,dj))
  Z=[]
  for u,U in zip(B[b],Lev):
   Z0=[]
   for w,V in zip(A[b],R):
    q=sum(((a&u).bit_count()%2)<<(m*i+j)for i,a in enumerate(V)for j,u in enumerate(U))
    add(W,tword(u,b,w,di,dj,c)|(q<<(wt+(b-1)*m*m)));Z0.append(q)
   Z.append(Z0)
  diag=sum(1<<((m+1)*i)for i in range(m))
  mc[b]=min((rank([sum(((x&t).bit_count()%2)<<j for j,x in enumerate(z))for z in Z])for t in range(1,1<<(m*m))if (t&diag).bit_count()%2),default=0)
 # Exact lower and upper color subset inequalities (can omit the largest case).
 if n>7:return dict(status='NOT RUN 15-color profile',column_counts=mc)
 assert m is not None
 low={};high={}
 for h in range(1,full+1):
  I=[b+1 for b in xi(h)];J=[b+1 for b in xi(full^h)]
  U={};V={}
  for b in J:
   for q in TU[b]:add(U,q)
   for q in TW[b]:add(V,q)
  low[h]=max(rank([rem(U,q)for q in Ty]),rank([rem(V,q)for q in Tx]))
  high[h]=min(sum(mc[b]for b in I),rank([z for b in I for z in DU[b]])//m,rank([z for b in I for z in DW[b]])//m)
 low[full]=max(low[full],cap);high[full]=min(high[full],cap)
 L=list(range(1,n+1));L.sort(key=lambda i:mc[i])
 bt=rem(W,TT)
 P=[rem(W,((sum(1<<((m+1)*j)for j in range(m)))<<(wt+(b-1)*m*m)))for b in L]
 need=[(h,low[h],high[h])for h in range(1,full+1)]
 # Any parity obstruction is read in the quotient by the same actual colored linear matrices.
 pp=[p for p in range(1<<n)if xsum(p,P)==bt]
 violated=[(h,a,b)for h,a,b in need if a>b]
 if violated:return dict(status='CLOSED',column_counts=mc,violated=violated[:12],possible_parities=len(pp),closed=True)
 if not pp:return dict(status='CLOSED',column_counts=mc,possible_parities=0,closed=True)
 idx=0; tested=0;found=None
 LL=[(h,a,b)for h,a,b in need]
 Suff=[sum(1<<(i-1)for i in L[j:])for j in range(n+1)]
 PFX={};A0=[0]*n
 def visit(j,N,h0):
  nonlocal tested,found
  tested+=1
  if (tested&4095)==0 and time.monotonic()>deadline:raise TimeoutError
  if N>cap or N+sum(mc[q]for q in L[j:])<cap:return
  if not any((g&((1<<j)-1))==h0 for g in pp):return
  for h,lo,hi in LL:
   a=sum(A0[k]for k in xi(h&~Suff[j]))
   if a>hi or a+sum(mc[k+1]for k in xi(h&Suff[j]))<lo:return
  if j==n:
   found=A0.copy();return
  c=L[j]
  for x in range(min(mc[c],cap-N)+1):
   A0[c-1]=x;visit(j+1,N+x,h0|((x&1)<<j))
   if found is not None:return
 try:visit(0,0,0)
 except TimeoutError:return dict(status='CAP',column_counts=mc,possible_parities=len(pp),tested=tested)
 return dict(status='CLOSED'if found is None else 'COUNT_BARRIER',column_counts=mc,possible_parities=len(pp),tested=tested,assignment=found,closed=found is None)

D=[]
for i,X in sorted(R.items()):
 for k,g,a,c,p,r,J in X[:5]:
  if c!=3:continue
  X=Q[k];M=X['terms'];D0=X['dims'];S=[i for i in range(3)if i!=a];da,dc=[D0[i]for i in S]
  cut=lambda x:sum(((x&q).bit_count()%2)<<j for j,q in enumerate(J))
  T=[(v[S[0]],cut(v[a]),v[S[1]])for v in M]
  W=screen(T,da,dc,c,p,r,31-g,time.monotonic()+14)
  print(i,k,g,a,c,p,r,W,flush=True)
  D.append(dict(case=i,k=k,gain=g,axis=a,compressed=c,exterior=p,exact_rank=r,projection=J,**W))
  if W.get('closed'):break
with open('FMM-A670-native-eight-tight-color-capacity-parity.json','x')as f:json.dump(D,f,indent=2);f.write('\n')
