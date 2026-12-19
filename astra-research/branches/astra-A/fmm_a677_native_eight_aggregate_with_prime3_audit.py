"""Reaudit retraction grade wins and signed F3 witnesses, retaining separate field claims."""
import json,itertools,collections,math
from fmm_a653_native_eight_independent_aggregate import koz,flat,matched,comp
from fmm_a656_native_eight_near_tight_small_grade_closure import C,T0,makemacro,add,rem,xi,rank
from fmm_a481_macro_one_block_flag_projection import change

Q=json.load(open('FMM-A663-native-eight-retracted-exterior-input.json')); E=json.load(open('FMM-A667-native-eight-retracted-exterior-raw-audit.json'))
O={tuple(r)for r in E['unresolved']};P=json.load(open('FMM-A668-native-eight-retracted-tight-grades.json'))
S=collections.defaultdict(list);B=collections.defaultdict(dict)
for line in open('FMM-A674-native-eight-retracted-tight-independent-replay.log'):
 t,*x=line.split()
 if t=='SIDE':
  cs,f,r,n,a,c=map(int,x);B[cs,f][r]=(n,a,c)
 if t=='PROFILE':
  cs,f,r,k,j,*L=map(int,x);I=iter(L);D={}
  for b in range(1,16):D[b]=[next(I)for _ in range(next(I))]
  assert next(I,None)is None;S[cs,f].append((r,(k,j),D))
def word(a,b,c,da,dc):
 return sum(1<<((k*4+j)*da+i)for i in xi(a)for j in xi(b)for k in xi(c))
Bcert=[]
for z in P:
 if not z['closed']:continue
 i,k=z['case'],z['k'];X=Q[k];assert X['case']==i and X['gain']==z['charge']
 I=C[i]['rep'];d,Z,M=makemacro(T0,I);A=X['axis'];K=X['kernel'];V=X['terms']
 if X['gain']:
  raw=[tuple(change(u,K)if a==A else u for a,u in enumerate(t))for t in M]
  assert matched(raw,V,list(range(len(M))))
  assert max(flat(M,b)-flat(raw,b)for b in range(3)if b!=A)==X['gain']
 else:assert [tuple(t)for t in V]==M
 a=z['axis'];q=z['projection'];dims=X['dims']
 lr=[j for j in range(3)if a!=j];d0,d1=[dims[j]for j in lr]
 PP=[tuple(comp(u,q)if j==a else u for j,u in enumerate(t))for t in V]
 assert koz(PP,a,4,z['exterior'],dims)==z['exact_rank']
 assert z['slack']==3*(31-z['charge'])-z['exact_rank']
 assert len(B[i,0])==len(B[i,1])==z['slack']+1
 t=0
 for t0 in PP:t^=word(t0[lr[0]],t0[a],t0[lr[1]],d0,d1)
 tests=0
 for g,_,U in S[i,0]:
  for h,_,W in S[i,1]:
   if g+h>z['slack']:continue
   G={}
   for b in range(1,16):
    for x in W[b]:
     for y in U[b]:add(G,word(x,b,y,d0,d1))
   tests+=1;assert rem(G,t)
 for I,Pm in C[i]['members']:
  assert matched([T0[k]for k in I],[T0[k]for k in C[i]['rep']],Pm)
  O.discard(tuple(I))
 print('BINARY',i,'join replay',tests,'verified total',6435-len(O),flush=True)
 Bcert.append(dict(case=i,k=k,rejoined=tests))
F2=O.copy()
SR=json.load(open('FMM-A672-native-eight-prime3-exterior-input.json'))
SIG=json.load(open('FMM-A671-native-signed-15-and-aligned-60-compact-exact.json'))['local']
def ff(A):
 A=[list(x)for x in A]
 if not A:return 0
 n=len(A[0]);r=0
 for j in range(n):
  l=next((k for k in range(r,len(A))if A[k][j]%3),None)
  if l is None:continue
  A[l],A[r]=A[r],A[l];u=A[r][j]%3
  A[r]=[u*x%3 for x in A[r]]
  for k in range(r+1,len(A)):
   v=A[k][j]%3
   if v:A[k]=[(x-v*y)%3 for x,y in zip(A[k],A[r])]
  r+=1
  if r==len(A):break
 return r
def koz3(X,D,a,c,p,F):
 left,right=[i for i in range(3)if i!=a];da,dc=D[left],D[right]
 I=[x for x in range(1<<c)if x.bit_count()==p];J={y:j for j,y in enumerate(x for x in range(1<<c)if x.bit_count()==p+1)}
 M=[[0]*(len(J)*dc)for _ in range(len(I)*da)]
 for t in X:
  u,v,w=t[left],t[a],t[right]
  b=[sum(x*y for x,y in zip(v,f))%3for f in F]
  for i,q in enumerate(I):
   for j,z in enumerate(b):
    if not z or q>>j&1:continue
    a0=(-1)**((q&((1<<j)-1)).bit_count())
    k=J[q|(1<<j)]
    for l,x in enumerate(u):
     if x:
      for m,y in enumerate(w):
       if y:M[i*da+l][k*dc+m]=(M[i*da+l][k*dc+m]+a0*z*x*y)%3
 return ff(M)
Int=[]
for s in open('FMM-A672-native-eight-prime3-exterior-search.log'):
 t,*v=s.split()
 if t!='BEST':continue
 i,a,c,p,r,slack,*q=map(int,v)
 if slack>=0:continue
 X=SR[i];d=X['dims'];J=X['subset'];P=[SIG[i]for i in J]
 widths=[d[0]//4,d[1]//3,d[2]//4]
 for j,b in enumerate(widths):
  L=[row[j]for row in P];M=[row[j][:b]for row in X['terms'][:8]]
  assert ff(L)==ff(M)==ff([u+v for u,v in zip(L,M)])==b
 # Check every aligned row against the coordinates independently justified above.
 for k,t in enumerate(X['terms']):
  p0,i0=divmod(k,8)
  for j,b in enumerate(widths):
   z=X['terms'][i0][j][:b];target=[0]*d[j]
   if j==1 and p0==3:target=z*3
   else:target[p0*b:p0*b+b]=z
   assert target==t[j]
 H=[[(p>>i&1)-(m>>i&1)for i in range(d[a])]for p,m in zip(q[::2],q[1::2])]
 v=koz3(X['terms'],d,a,c,p,H)
 assert v==r and r>31*math.comb(c-1,p)
 print('PRIME3',J,r,flush=True)
 O.discard(tuple(J));Int.append(dict(subset=J,matrix_rank=r,projection=H,axis=a,dimension=c,exterior=p))
print('COUNTS rank32 over F2',6435-len(F2),'over integers',6435-len(O),'unresolved integer',len(O))
with open('FMM-A677-native-eight-aggregate-with-prime3-audit.json','x')as f:json.dump(dict(F2_certified=6435-len(F2),integer_certified=6435-len(O),new_binary=Bcert,prime3=Int,unresolved_binary=sorted(F2),unresolved_integer=sorted(O)),f,indent=2);f.write('\n')
