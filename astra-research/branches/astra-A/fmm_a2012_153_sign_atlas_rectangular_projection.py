"""Exact simultaneous hyperplane census for all strict sign gauge classes
of KW 6^3/153. Physical sign gauges preserve all counts. Candidate only until
expanded via independent exact Brent in the target rectangle."""
import collections as co,itertools as it,json
from pathlib import Path
from fmm_a1992_KW_rank153_F2_mod4_audit import inds
from fmm_a1776_external_anchor_stopping_sets import frame

def sign_classes(F):
 ix=[[[i for i,z in enumerate(v)if z]for v in t]for t in F]
 N={};variables=[]
 for q,t in enumerate(ix):
  for h,ids in enumerate(t):
   for j,i in enumerate(ids):
    if not(j==0 and h in (0,1)):N[q,h,i]=1<<len(variables);variables.append((q,h,i))
 x=[0]*46656
 for q,t in enumerate(ix):
  for a,b,c in it.product(*t):x[(36*a+b)*36+c]^=N.get((q,0,a),0)^N.get((q,1,b),0)^N.get((q,2,c),0)
 E={}
 for m in x:
  while m:
   i=m.bit_length()-1
   if i not in E:E[i]=m;break
   m^=E[i]
 free=sorted(set(range(len(variables)))-set(E));B=[]
 for j in free:
  s=1<<j
  for i,t in sorted(E.items()):
   if (t&s).bit_count()%2:s|=1<<i
  assert all(not(t&s).bit_count()%2 for t in x)
  B.append(s)
 def insert(D,x):
  while x:
   i=x.bit_length()-1
   if i not in D:D[i]=x;return True
   x^=D[i]
  return False
 D={}
 for g in range(18):
  flip=lambda h,i:int(g in (6*h+i//6,6*((h+1)%3)+i%6))
  z=0
  for q,h,i in variables:
   base=flip(h,i)
   if h<2:base^=flip(h,ix[q][h][0])
   else:base^=flip(0,ix[q][0][0])^flip(1,ix[q][1][0])
   if base:z^=N[q,h,i]
  assert all(not(t&z).bit_count()%2 for t in x);insert(D,z)
 g0=len(D);Q=[]
 for t in B:
  if insert(D,t):Q.append(t)
 assert len(Q)==len(free)-g0
 Z={s:sum(((t&q).bit_count()%2)<<j for j,q in enumerate(Q))for s,t in N.items()}
 return ix,variables,Q,Z
def get_specs(F,ix,Z):
 out=[]
 for q,t in enumerate(ix):
  for h,R in enumerate(t):
   I=sorted(set(i//6 for i in R));J=sorted(set(i%6 for i in R))
   if len(I)*len(J)!=len(R):continue
   v=lambda i,j: (Z.get((q,h,6*i+j),0),int(F[q][h][6*i+j]<0))
   def xor(*x):
    a=b=0
    for v,w in x:a^=v;b^=w
    return a,b
   origin=v(I[0],J[0])
   eq=list(set(xor(v(i,j),v(I[0],j),v(i,J[0]),origin)for i,j in it.product(I,J)))
   rows=[(i,xor(v(i,J[0]),origin))for i in I]
   cols=[(j,xor(v(I[0],j),origin))for j in J]
   out.append((q,h,eq,rows,cols))
 return out
def evalword(Z,z):
 v=[0]*6
 for j,(m,e)in Z:v[j]=1-2*(((m&z).bit_count()%2)^e)
 return tuple(v)

def cover(L,R):
 if not L and not R:return 0,((),())
 best=max([0,*[a.bit_count()for a in L.values()],*[a.bit_count()for a in R.values()]])
 arg=((),())
 for u,X in L.items():
  for v,Y in R.items():
   if not sum(a*b for a,b in zip(u,v)):continue
   z=(X|Y).bit_count()
   if z>best or (z==best and (not arg[0])):best=z;arg=(u,v)
 return best,arg
def main():
 P='FMM-A1993-KW-153-fixed-support-lift-result-TERNARY-EXACT-0.json'
 U=json.load(open(P));F=[[U[w][q]for w in 'uvw']for q in range(153)]
 ix,V,Q,Z=sign_classes(F);B=get_specs(F,ix,Z)
 O=[];C=[]
 for v in range(1<<len(Q)):
  W=[co.defaultdict(int)for i in range(6)]
  for q,h,eq,rs,cs in B:
   if any((w&v).bit_count()%2!=z for w,z in eq):continue
   W[2*h][evalword(rs,v)]|=1<<q
   W[2*h+1][evalword(cs,v)]|=1<<q
  for t in range(3):
   death,(u,z)=cover(W[2*((t+2)%3)+1],W[2*t])
   if u and z:C.append((death,t,v,u,z))
   O.append(death)
 best=sorted(C,reverse=True);distinct=[];seen=set()
 for d,t,v,u,z in best:
  if (t,u,z)in seen:continue
  seen.add((t,u,z));distinct.append([d,t,v,list(u),list(z)])
  if len(distinct)==48:break
 R=dict(source=P,gauge_classes=1<<len(Q),rank1_compatible_supports=len(B),highest=max(O),
        classes=[[*k,v]for k,v in sorted(co.Counter((d,t)for d,t,*_ in C).items())],distinct_best=distinct)
 print('best KW sign projection',best[:5], 'raw min',153-max(O),flush=True)
 with open('FMM-A2012-KW-153-sign-atlas-566-hyperplanes-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
