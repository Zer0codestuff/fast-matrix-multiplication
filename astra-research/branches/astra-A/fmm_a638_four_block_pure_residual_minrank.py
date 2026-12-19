"""Characterize the exact pure branch after the quotient forces its sixteen private coloop atoms."""
import json,re
from fmm_a481_macro_one_block_flag_projection import kspaces
from fmm_a478_coupled_macro_substitution_closure import rank

src=iter(open('FMM-A634-four-block-symmetric-grade-atom-intersection.txt'))
assert int(next(src))==2
P={};G={};S={}
for line in open('FMM-A637-four-block-pure-grade-joint-kernel.log'):
 t,*v=line.split();i,m,*q=map(int,v)
 if t=='UNIVERSAL':G[i]=q
 if t=='SPECIAL':S.setdefault(i,{})[m]=q
def rem(v,B):
 for b in sorted(B,key=int.bit_length,reverse=True):
  if v>>(b.bit_length()-1)&1:v^=b
 return v
def rep(B):
 out={}
 for q in range(1<<len(B)):
  v=0
  for i,b in enumerate(B):
   if q>>i&1:v^=b
  out[v]=q
 assert len(out)==1<<len(B)
 return out
def mul(A,W,d):
 return sum(W<<(i*d) for i in range(A.bit_length()) if A>>i&1)
def feasible(eq):
 B={}
 for v,y in eq:
  while v:
   p=v.bit_length()-1
   if p not in B:B[p]=(v,y);break
   z,w=B[p];v^=z;y^=w
  if not v and y:return None
 x=[0]*4
 for p,(u,y) in sorted(B.items()):
  for j in range(p):
   if u>>j&1:y^=x[j]
  x[p]=y
 return x
def optimum(A,B,d,e):
 # A/B use local separate private dimensions and common 6D K coordinates.
 for R in range(d):
  rec=[]
  for K in kspaces(d,d-R):
   E=[]
   for q in K:
    for j in range(e):
     y=0
     for a,w,x in A:
      if ((q&a).bit_count()%2) and w>>j&1:y^=x
     u=sum((1<<i) for i,(a,w,x) in enumerate(B) if ((q&a).bit_count()%2) and w>>j&1)
     E.append((u,y))
   X=feasible(E)
   if X is not None:rec.append(dict(kernel=K, vars=X))
  if rec:return R,rec
 return d,[]

DOC={}
for z in range(2):
 i,n,*P=map(int,next(src).split());R=[tuple(map(int,next(src).split())) for _ in range(n)]
 K=G[i]; KR=rep(K); J=S[i]; assert rank(K)==6 and len(J)==16
 A={b:(a,b,c) for a,b,c in R if c not in KR}
 assert set(A)==set(J) and len(A)==16 and len({b for a,b,c in R})==28
 vals=[]
 for b,(a,_,c) in A.items():
  Jb=rep(J[b]);assert c in Jb and all(x in Jb for x in KR)
  vals.append(mul(b,rem(c,K),18))
 assert rank(vals)==16
 for j in range(4):
  L=[(a>>(5*j),b>>(4*j),KR[c]) for a,b,c in R if c in KR and a>>(j*5)&31]
  H=[(a>>(5*j),b>>(4*j),0) for a,b,c in A.values() if a>>(5*j)&31]
  assert len(L)==3 and len(H)==4
  Su,Hu=optimum(L,H,5,4)
  Sw,Hw=optimum([(b,a,c)for a,b,c in L],[(b,a,c)for a,b,c in H],4,5)
  print(i,j,'min',Su,Sw,'witnesses',len(Hu),len(Hw),flush=True)
  DOC.setdefault(i,[]).append(dict(block=j, minimum_private_A=Su, minimum_private_W=Sw, example_A=Hu[:2], example_W=Hw[:2], residual=L, forced=H))
with open('FMM-A638-four-block-pure-residual-minrank.json','x') as out:json.dump(DOC,out,indent=2);out.write('\n')
