"""Circuit-free exact replay of all five case-99 rank-31 palette profiles."""
import json,collections,itertools,time
from fmm_a656_native_eight_near_tight_small_grade_closure import C,T0,makemacro,profiles,kword,tword,add,rem,rank,xi,xsum,basis,kernel

A=json.load(open('FMM-A656-native-eight-near-tight-small-grade-closure.json'))
B=json.load(open('FMM-A657-native-eight-projected-color-rank-cuts.json'))
def annihilator(V,d):
 return kernel([sum(((x>>i)&1)<<j for j,x in enumerate(V))for i in range(d)])
def rref(E):
 R={}
 for a,b in E:
  y=add(R,a,b)
  if y==1:return None
 return R
def append(R,E):
 S=R.copy()
 for a,b in E:
  if add(S,a,b)==1:return None
 return S
def closed(P,K,cols,other,d,limit=31):
 # Original variables contain both common residual rows, never independent copies per color.
 eq=[];col=[sum(((a>>j)&1)<<i for i,a in enumerate(cols))for j in range(len(P))]
 What={b:annihilator(U,d)for b,U in other.items()}
 N=collections.defaultdict(list);Delta=[]
 for i,(b,u) in enumerate(P):
  l=sum(((k>>i)&1)<<j for j,k in enumerate(K));Delta.append(l);N[b].append(i)
  for q in What[b]:eq.append((sum(q<<(d*j)for j in xi(l)),(q&col[i]).bit_count()%2))
 S=rref(eq)
 if S is None:return dict(feasible=False,kind='linear')
 groups=[];off=0
 for b,L in sorted(N.items()):
  # Split the formal color matrix into the invariant column span and its at-most-two flex rows.
  F={};Z={}
  for i in L:
   y=add(F,Delta[i],col[i])
   if y is not None:add(Z,y)
  off+=len(Z)
  if not F:continue
  Q=annihilator([v for v,_ in Z.values()],d)
  N0=[[] for _ in range(1<<len(F))]
  X0=list(F.values());p=len(X0);assert p in (1,2)
  for t in range(1,1<<p):
   x=xsum(t,[a for a,b in X0]);y=xsum(t,[b for a,b in X0])
   N0[t]=[(sum(q<<(d*j)for j in xi(x)),(q&y).bit_count()%2)for q in Q]
  if p==1:groups.append((b,[(0,N0[1]),(1,[])]))
  else:groups.append((b,[(0,N0[1]+N0[2]),(1,N0[1]),(1,N0[2]),(1,N0[3]),(2,[])]))
 start=time.monotonic();count=0;reject=0;budget=limit-off;R0={}
 def solve(J,S,g):
  nonlocal count,reject,R0
  count+=1
  if count%512==0 and time.monotonic()-start>40:raise TimeoutError
  if g<0:reject+=1;return None
  if not J:return S
  # The minimum of each remaining color is a lower bound, even with its equations relaxed from the other colors.
  Cs=[];m0=0
  for i in J:
   b,p=groups[i];G=[(c,R)for c,E in p if c<=g and (R:=append(S,E))is not None]
   if not G:reject+=1;return None
   f=min(c for c,_ in G);m0+=f
   Cs.append((i,f,G))
  if m0>g:reject+=1;return None
  A=[]
  for i,f,G in Cs:
   A.append(([(c,R)for c,R in G if c+ m0-f<=g],i))
  X,i=min(A,key=lambda q:(len(q[0]),-max(len(S2)for _,S2 in q[0]),q[1]))
  K=[j for j in J if j!=i]
  for c,R in X:
   if (r:=solve(K,R,g-c))is not None:return r
  return None
 try:Q=solve(list(range(len(groups))),S,budget)
 except TimeoutError:return dict(feasible=None,kind='timeout',nodes=count,base=off)
 return dict(feasible=Q is not None,kind='complete affine-branch',nodes=count,rejected=reject,linear_rank=len(S),base=off,budget=budget,color_groups=[b for b,p in groups])

if __name__=='__main__':
 i=99;x=C[i];I=x['rep'];Q0=x['certificate'];d,_,M=makemacro(T0,I);d=[4*d[0],3*d[1],4*d[2]];j=Q0['axis'];a,b=[i for i in range(3)if i!=j];F=Q0['projection'];s=31*Q0['scale']-Q0['matrix_rank']
 def cut(v):return sum(((v&w).bit_count()%2)<<j for j,w in enumerate(F))
 H=[(v[a],cut(v[j]),v[b])for v in M];di,dj,p,R0=d[a],d[b],Q0['exterior'],Q0['matrix_rank']
 AT={g:D for g,D in profiles(H,di,dj,p,R0,s,time.monotonic()+80)[0]}
 Q=[]
 for prof in B:
  if prof['case']!=99:continue
  g,h=prof['profile'];U,V=prof['solves'];check=closed(*V[4:],AT[tuple(g)],dj)
  print('PROFILE',g,h,check,flush=True)
  Q.append(dict(case=99,profile=prof['profile'],**check))
 assert len(Q)==5
 with open('FMM-A660-native-eight-case99-independent-exact-branch.json','x')as f:json.dump(Q,f,indent=2);f.write('\n')
