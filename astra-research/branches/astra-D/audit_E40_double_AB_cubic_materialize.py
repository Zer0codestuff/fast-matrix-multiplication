"""Recover each exact B⊗C kernel from E40's physically materialized factors, no assumed gauge."""
from pathlib import Path
from collections import defaultdict
from itertools import product,combinations
from fractions import Fraction as F
from math import gcd,lcm
import gzip,hashlib,json,sys
import verify_tensor as V

def tag(x):
 k,v,r=x;k0=tuple(v)
 return k,(min(k0[i:]+k0[:i]for i in range(3)) if k=='cube' else k0),r

def kernel(A,ip=None):
 rows=defaultdict(list);n=len(A)
 for j,(b,c) in enumerate(A):
  for (x,u),(y,v) in product(b,c):rows[x,y].append((j,F(u*v)))
 E={}
 for R in rows.values():
  x=[F(0)]*n
  for i,q in R:x[i]+=q
  for i,c in enumerate(x):
   if not c:continue
   if i in E:
    row=E[i]
    for j in range(i,n):x[j]-=c*row[j]
   else:E[i]=[q/c for q in x];break
 F0=[]
 for j0 in (i for i in range(n)if i not in E):
    u=[F(0)]*n;u[j0]=F(1)
    for i in sorted(E,reverse=True):u[i]=-sum(E[i][j]*u[j] for j in range(i+1,n))
    assert all(not sum(u[i]*q for i,q in row)for row in rows.values())
    F0.append((j0,u))
 if ip is None:return F0,len(rows)
 assert len(F0)==1;u=F0[0][1]
 assert u[ip] and all(u)
 return [q/u[ip]for q in u],len(rows)

def run(p,cuts,axis):
 d,T,ring,layout,sha=V.read(p);A=json.loads(Path(str(p).removesuffix('.txt.gz')+'-tags.json').read_text())
 assert len(T)==len(A);T0=[tag(x)for x in A];idx={t:i for i,t in enumerate(T0)}
 assert len(idx)==len(A)
 formal=json.loads(Path('../astra-E/E38-odd-multishear-cubic-pair-identity.json').read_text())
 R=[]
 for u in combinations(cuts,3):
  def tr(t):k,J,j=t;return tag((k,tuple(u[i]for i in J),j))
  if axis==0:
   for z in formal:
    pivot=idx[tr(z['pivot'])];terms=[idx[tr(g)]for g,w in z['terms']]
    W,n=kernel([T[i][2:]for i in terms],terms.index(pivot))
    R.append((pivot,dict(zip(terms,W)),n))
  else:
   Q=[]
   for V0 in ((0,1,2),(0,2,1)):
    Q.extend(('cube',V0,j)for j in (0,1))
    Q.extend(('tri',V0[i:]+V0[:i],j)for i in range(3)for j in (0,1))
   inds=[idx[tr(g)]for g in Q if tr(g) in idx];assert len(inds)==14
   W,n=kernel([(T[i][1],T[i][3])for i in inds]);assert len(W)==2
   for p0,A0 in W:
    R.append((inds[p0],{i:v for i,v in zip(inds,A0,strict=True)if v},n if p0==W[0][0] else 0))
 P={q for q,w,z in R};assert len(P)==len(R) and all(set(w)&P=={q}for q,w,z in R)
 L=defaultdict(dict)
 for p0,A0,n in R:
  for i,v in A0.items():
   if i!=p0:L[i][p0]=-v*T[p0][0]/T[i][0]
 out=[];live=[];Z=[]
 for i,(w,*t) in enumerate(T):
  if i in P:continue
  X=defaultdict(F,t[axis])
  for j,c in L[i].items():
   for a,b in T[j][axis+1]:X[a]+=c*b
  X={a:b for a,b in X.items()if b}
  if not X:Z.append(T0[i]);continue
  den=lcm(*(c.denominator for c in X.values()));aa=[(a,int(den*c))for a,c in sorted(X.items())];g=gcd(*(c for a,c in aa));w*=F(g,den)
  f=[w.numerator,w.denominator]
  t[axis]=[(a,c//g)for a,c in aa]
  for Q0 in t:f.extend([len(Q0),*(c for ac in Q0 for c in ac)])
  out.append(' '.join(map(str,f))+'\n');live.append(T0[i])
 name=f"{d[0]}x{d[1]}x{d[2]}_m{len(out)}_Q_E40-double-AB-plus-{'two-cubics' if axis else 'cubic'}.txt.gz";h=hashlib.sha256()
 with gzip.GzipFile(filename=name,mode='wb',mtime=0,compresslevel=5) as f:
  for L0 in (f'FMMQ1 {d[0]} {d[1]} {d[2]} {len(out)}\n',*out):
   a=L0.encode();h.update(a);f.write(a)
 Path(name.removesuffix('.txt.gz')+'-tags.json').write_text(json.dumps(live)+'\n')
 D=dict(source=p.name,source_sha=sha,shape=d,source_rank=len(T),active=len(out),physical_exact_pair_rows=sum(n for i,A0,n in R),dropped_pivots=[T0[i]for i in sorted(P)],additional_zeros=Z,sha256_uncompressed=h.hexdigest(),artifact=name)
 Path(name.removesuffix('.txt.gz')+'-certificate.json').write_text(json.dumps(D,indent=2)+'\n');print(D,flush=True)
if __name__=='__main__':run(Path(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))),int(sys.argv[3])if len(sys.argv)>3 else 0)
