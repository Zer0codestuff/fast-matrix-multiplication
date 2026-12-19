"""Preserve compressed-color assignments and solve separate forced coefficient ranks."""
import json,time,collections
from fmm_a656_native_eight_near_tight_small_grade_closure import C,T0,makemacro,profiles,kword,tword,add,rem,rank,xi,xsum,basis

R=json.load(open('FMM-A656-native-eight-near-tight-small-grade-closure.json'))
def cuts(T,d,D):
 Position=[];B={};K=[];P=[]
 for b,U in sorted(D.items()):
  P.extend((b,u)for u in U)
 for i,(b,u) in enumerate(P):
  v=add(B,kword(b,u,d),1<<i)
  if v is not None:K.append(v)
 O=[]
 for a in range(T):
  z=0
  for x,b,y in G:
   if x>>a&1:z^=kword(b,y,d)
  v=0
  while z:
   i=z.bit_length()-1
   assert i in B
   u,f=B[i];z^=u;v^=f
  O.append(v)
 J=collections.defaultdict(list)
 for i,(b,u) in enumerate(P):J[b].append(i)
 vals={}
 for b,L in sorted(J.items()):
  mask=sum(1<<l for l in L);Y={};[add(Y,k&mask)for k in K]
  v=rank([rem(Y,o&mask)for o in O]);vals[b]=v
 return sum(vals.values()),len(P),len(B),vals,P,K,O

if __name__=='__main__':
 O=[]
 for rr in R:
  if not rr['survivors'] if 'survivors' in rr else True:continue
  i=rr['case'];x=C[i];I=x['rep'];Q=x['certificate']; d,_,M=makemacro(T0,I);d=[4*d[0],3*d[1],4*d[2]]
  j=Q['axis'];a,b=[i for i in range(3)if i!=j];F=Q['projection'];s=31*Q['scale']-Q['matrix_rank']
  def cut(v):return sum(((v&w).bit_count()%2)<<j for j,w in enumerate(F))
  H=[(v[a],cut(v[j]),v[b])for v in M];di,dj,p,R0=d[a],d[b],Q['exterior'],Q['matrix_rank']
  deadline=time.monotonic()+80
  A={g:D for g,D in profiles(H,di,dj,p,R0,s,deadline)[0]}
  rev=[(y,b,x)for x,b,y in H]
  B={g:D for g,D in profiles(rev,dj,di,3-p,R0,s,deadline)[0]}
  for g,h,r in rr['survivors']:
   G=H;U=cuts(di,dj,A[tuple(g)])
   G=rev;V=cuts(dj,di,B[tuple(h)])
   J={b:max(U[3].get(b,0),V[3].get(b,0))for b in range(1,16)}
   p=sum(J.values())
   print(i,g,h,'far',U[:3],'near',V[:3],'weight',p,flush=True)
   O.append(dict(case=i,profile=[g,h],color_lb=J,weight=p,solves=[U,V]))
 with open('FMM-A657-native-eight-projected-color-rank-cuts.json','x')as f:json.dump(O,f,indent=2);f.write('\n')
