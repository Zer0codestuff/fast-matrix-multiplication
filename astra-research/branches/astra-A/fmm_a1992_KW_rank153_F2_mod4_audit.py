"""A1992. Independent exact binary replay, physical rank invariant, and
complete compatibility over Z/4 allowing all support changes by even corrections."""
from pathlib import Path
import collections as co,itertools as it,hashlib,json
from fmm_a1776_external_anchor_stopping_sets import frame

def inds(x):
 while x:
  i=x.bit_length()-1;yield i;x^=1<<i
def read(p):
 raw=Path(p).read_bytes();x=list(map(int,raw.split()));m,n,p0,k=x[:4];assert (m,n,p0)==(6,6,6)and len(x)==4+3*k
 return [tuple(x[4+3*i:7+3*i])for i in range(k)],hashlib.sha256(raw).hexdigest()
def rank(rows):
 D={}
 for x in rows:
  while x:
   k=x.bit_length()-1
   if k in D:x^=D[k]
   else:D[k]=x;break
 return len(D)
def pattern(F):
 return co.Counter(tuple(rank([(x>>(6*i))&63 for i in range(6)])for x in t)for t in F)
def exact_mod4(F):
 C=[0]*46656;L=[0]*46656
 for r,(a,b,c) in enumerate(F):
  for i,j,k in it.product(inds(a),inds(b),inds(c)):C[(36*i+j)*36+k]+=1
  for h in range(3):
   i,j=(h+1)%3,(h+2)%3
   for x,y,z in it.product(inds(F[r][i]),inds(F[r][j]),range(36)):
    I=[0]*3;I[i]=x;I[j]=y;I[h]=z
    L[(I[0]*36+I[1])*36+I[2]]^=1<<(108*r+36*h+z)
 T={ (6*i+j,6*j+k,6*k+i)for i,j,k in it.product(range(6),repeat=3)}
 E=[];D={};test=0;bad=None
 for x,c in enumerate(C):
  i,k=divmod(x,36);i,j=divmod(i,36);g=int((i,j,k)in T)
  assert (c-g)%2==0
  b=((g-c)//2)&1;v=L[x];E.append((v,b))
 assert sum(int(x%2)for x in C)==216
 for i,(l,r)in enumerate(E):
  y=l;z=r;a=1<<i
  while y:
   j=y.bit_length()-1
   if j not in D:D[j]=(y,z,a);break
   Y,Z,A=D[j];y^=Y;z^=Z;a^=A
  else:
   if z:
    bad=list(inds(a));break
  test+=1
 if bad is not None:
  l=r=0
  for i in bad:Y,Z=E[i];l^=Y;r^=Z
  assert (l,r)==(0,1)
  return dict(state='blocked-mod4',rows=test+1,affine_rank=len(D),contradiction_indices=bad,all_coefficients=46656)
 sol={}
 for i,(v,z,a)in sorted(D.items()):
  sol[i]=z^sum(sol.get(j,0)for j in inds(v^(1<<i)))%2
 assert all(sum(sol.get(j,0)for j in inds(v))%2==z for v,z in E)
 return dict(state='mod4-satisfiable',affine_rank=len(D),rows=len(E),solution=[i for i,z in sol.items()if z],all_coefficients=46656)
def main():
 P=Path('FMM-A1989-KW-F2-improved-1.txt');F,d=read(P);assert len(F)==153
 S,*_=frame()
 X=[tuple(sum((int(w.get(i,0))%2)<<i for i in range(36))for w in f)for f in S];assert all(map(all,X))
 A=pattern(F);B=pattern(X);C=set(F)&set(X)
 iso=any(co.Counter({tuple(k[h]for h in p):v for k,v in A.items()})==B for p in it.permutations(range(3)))
 R=dict(seed=P.name,sha=d,width=len(F),exact_binary=True,physical_pattern_sorted=[[*t,v]for t,v in sorted(A.items())],
        reference_pattern=[[*t,v]for t,v in sorted(B.items())],same_rank_pattern_up_to_axis=iso,literal_common_terms=len(C))
 R.update(exact_mod4(F))
 print({k:v if k!='contradiction_indices'else len(v)for k,v in R.items() if k not in ('proof','physical_pattern_sorted','reference_pattern','solution')},flush=True)
 with open('FMM-A1992-KW-153-binary-lineage-and-mod4-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
