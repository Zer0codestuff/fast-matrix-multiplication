"""Necessary per-color minimum ranks with shared-consistency variable fibers, under exact linear constraints."""
import json,collections,itertools,time
from fmm_a656_native_eight_near_tight_small_grade_closure import C,T0,makemacro,profiles,kword,tword,add,rem,rank,xi,xsum,basis,kernel
from fmm_a658_native_eight_exact_two_kernel_colored_rank import constraints,affine,annihilator

i=43; x=C[i];I=x['rep'];Q0=x['certificate']; d,_,M=makemacro(T0,I);d=[4*d[0],3*d[1],4*d[2]]
j=Q0['axis'];a,b=[i for i in range(3)if i!=j];F=Q0['projection'];s=31*Q0['scale']-Q0['matrix_rank']
def cut(v):return sum(((v&w).bit_count()%2)<<j for j,w in enumerate(F))
H=[(v[a],cut(v[j]),v[b])for v in M];di,dj,p,R0=d[a],d[b],Q0['exterior'],Q0['matrix_rank']
A={g:D for g,D in profiles(H,di,dj,p,R0,s,time.monotonic()+80)[0]}
Q=json.load(open('FMM-A657-native-eight-projected-color-rank-cuts.json'))
R=[]
def add_equations(B,E):
 A=B.copy()
 for x,y in E:
  if add(A,x,y)==1:return None
 return A
def reduce_affine(E,x,y):
 for j,(z,t)in sorted(E.items(),reverse=True):
  if x>>j&1:x^=z;y^=t
 return x,y
for W in Q:
 if W['case']!=43:continue
 g,h=W['profile'];Y=A[tuple(g)];U,V=W['solves'];P,K,CO=V[4:];E,L,row,status=constraints(P,Y,di,K,CO);assert status
 Delta=[sum(((k>>i)&1)<<j for j,k in enumerate(K))for i in range(len(P))]
 J=collections.defaultdict(list)
 for i,(b,u) in enumerate(P):J[b].append(i)
 O={}
 for b,ids in sorted(J.items()):
  n=len(ids);Z={};dims=collections.Counter();RHS={}
  for q in range(1,1<<n):
   x=xsum(q,[Delta[i]for i in ids]);y=xsum(q,[row[i]for i in ids])
   EQ=[reduce_affine(E,sum(1<<(di*j+k)for j in xi(x)),(y>>k)&1)for k in range(di)]
   B=add_equations({},EQ)
   if B is not None:Z[q]=list(B.values());dims[len(B)]+=1
  bound=n-((len(Z)+1).bit_length()-1)
  # Branch on whole kernel subspaces, pruning by affine consistency.
  # To avoid an unbounded run, use all finite levels up to three or stop once an exact minimum is certified.
  K0=[(0,{},tuple())];num=0;level=0;t=time.monotonic()
  H0={(0,)}
  while K0:
   NX=[];Seen=set();level+=1
   for _,E0,B in K0:
    G={0}
    for l in B:G|={x^l for x in G}
    for q in sorted(Z):
     if q in G:continue
     Y=tuple(sorted(G|{x^q for x in G}))
     if any(x and x not in Z for x in Y):continue
     if Y in Seen:continue
     Seen.add(Y);F1=add_equations(E0,Z[q]);num+=1
     if F1 is not None:NX.append((q,F1,(*B,q)))
    if time.monotonic()-t>2 or len(NX)>12000:break
   if time.monotonic()-t>2 or len(NX)>12000:break
   if not NX:
    bound=max(bound,n-(level-1));break
   K0=NX
  O[b]=dict(dim=n,count_zero_possible=len(Z), eq_dimensions=dims,rank_lower=bound,level=level,joins=num,complete=(not NX))
 total=sum(x['rank_lower']for x in O.values());print(W['profile'],total,[(b,x['rank_lower'],x['count_zero_possible'])for b,x in O.items()],flush=True)
 R.append(dict(profile=W['profile'],bound=total, colors=O))
with open('FMM-A664-native-eight-case43-local-affine-minranks.json','x')as f:json.dump(R,f,indent=2);f.write('\n')
