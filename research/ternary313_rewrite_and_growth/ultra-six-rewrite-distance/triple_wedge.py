#!/usr/bin/env python3
"""Exterior multiplication on all three factors, not just one."""
from signed_exterior import *
def wedges(n,p,v):
 src=[sum(1<<j for j in I)for I in C(range(n),p)];out={sum(1<<j for j in I):i for i,I in enumerate(C(range(n),p+1))}
 return [[(out[s|1<<j], x*((-1)**((s&((1<<j)-1)).bit_count())))for j,x in enumerate(v)if x and not(s>>j&1)]for s in src]
def multi(F,n,ps,prime=2):
 rk=len(F[0]);Q=[[wedges(n[a],ps[a],v)for v in F[a]]for a in range(3)]
 ds=[math.comb(k,p)for k,p in zip(n,ps)];es=[math.comb(k,p+1)for k,p in zip(n,ps)];P0=math.prod(es);vecs=[]
 if prime==2:
  for i0,i1,i2 in itertools.product(*(range(v) for v in ds)):
   w=0
   for j in range(rk):
    for (a,x),(b,y),(c,z) in itertools.product(Q[0][j][i0],Q[1][j][i1],Q[2][j][i2]):
     if (x*y*z)%2:w^=1<<((a*es[1]+b)*es[2]+c)
   vecs.append(w)
  return rank(vecs)
 # exact finite-field sparse Gaussian elimination; fill-in stays small
 # for the exceptional tensors in this study.
 B={}
 for i0,i1,i2 in itertools.product(*(range(v)for v in ds)):
  w={}
  for j in range(rk):
   for (a,x),(b,y),(c,z) in itertools.product(Q[0][j][i0],Q[1][j][i1],Q[2][j][i2]):
    k=(a*es[1]+b)*es[2]+c;w[k]=(w.get(k,0)+x*y*z)%prime
  w={k:v for k,v in w.items()if v}
  while w:
   k=min(w)
   if k not in B:
    h=pow(w[k],-1,prime);B[k]={i:v*h%prime for i,v in w.items()};break
   h=w[k]
   for i,v in B[k].items():
    f=(w.get(i,0)-h*v)%prime
    if f:w[i]=f
    elif i in w:del w[i]
 return len(B)
def check(T,I,prime):
 Fs,J=zip(*(compress([m[i]for i in I])for m in T));n=[len(v)for v in J];r=len(I);cases=[]
 for ps in itertools.product(*(range(k) for k in n)):
  cap=math.prod(math.comb(k-1,p) for k,p in zip(n,ps))
  dims=[math.prod(math.comb(k,p+d)for k,p in zip(n,ps))for d in (0,1)]
  if min(dims)>(r-1)*cap and sum(p not in (0,k-1)for k,p in zip(n,ps))>=2:
   cases.append((max(dims),cap,ps,dims))
 # compress() returns mod 1009 residues; when working mod 2 extract the
 # signed entries of the original source at the chosen coordinates.
 Fs=[[[T[a][i][j] for j in J[a]]for i in I]for a in range(3)]
 for _,cap,ps,ds in sorted(cases):
  rk=multi(Fs,n,ps,prime)
  if rk>(r-1)*cap:return {"prime":prime,"coordinates":J,"powers":ps,"dims":ds,"rank":rk,"atom_cap":cap}
 return None
def main():
 d=json.loads(src.read_bytes());T=[d[k]for k in "uvw"]
 st=json.loads((D/"eight-signed-short.json").read_text())["unresolved"];g={};fail=[]
 for I in st:
  z=check(T,I,2) or check(T,I,1009)
  if z:g[str(I)]=z
  else:fail.append(I)
 print(json.dumps({"certificates":g,"unresolved":fail},indent=2))
if __name__=="__main__":main()
