"""Expand an integer saturated sketch core with an audited FMMQ1 seed."""
from collections import defaultdict
from pathlib import Path
import hashlib,gzip,sys,json
P=Path(__file__).parent;sys.path.insert(0,str(P.parents[1]/'coded-evidence'))
from emit_three import orient

def run(core,src,out,s,gauge=None):
 J=json.loads(core.read_text());m,p,a,c=J['core'];L=J['calls'];u,v=J['inflate'];X=J['X'];Y=J['Y'];D=J['decoder'];A=m*u;B=p*v;C=c*v;E=a*u;H=hashlib.sha256();T=[]
 P0=[[[ (j,v)for j,v in enumerate(x) if v] for x in z]for z in X];Q0=[[[ (j,v)for j,v in enumerate(x)if v]for x in z]for z in Y]
 inv=[[[[(j//p,j%p,D[j][l*a*c+i*c+k])for j in range(m*p)if D[j][l*a*c+i*c+k]]for k in range(c)]for i in range(a)]for l in range(L)]
 G=json.loads(gauge.read_text()) if gauge else None
 def coord(l,i,k):
  if G and l==G["call"]:return G["row"][i],G["col"][k]
  return i,k
 def out_factor(l,z):
  R=defaultdict(int)
  for key,w in z.items():
   k,i=divmod(key,E);i,k=coord(l,i,k);i,h=divmod(i,u);k,j=divmod(k,v)
   for I,K,c0 in inv[l][i][k]:R[(K*v+j)*A+(I*u+h)]+=w*c0
  return {i:w for i,w in R.items() if w}
 with gzip.open(src,'rt')as f:
  hdr=f.readline().split();old=tuple(map(int,hdr[1:4]));rank=int(hdr[4]);assert hdr[0]=='FMMQ1'
  for line in f:
   it=iter(map(int,line.split()));n=next(it);d=next(it);factors=[{next(it):next(it)for _ in range(next(it))}for _ in range(3)];assert next(it,None) is None;T.append((n,d,*orient(old,(E,s,C),factors)))
 assert len(T)==rank
 active=sum(bool(out_factor(l,z[-1]))for l in range(L)for z in T) if J.get("unused_measurements") else L*rank
 def wr(f,l):q=(l+'\n').encode();H.update(q);f.write(q)
 def enc(x):v=sorted((j,w)for j,w in x.items()if w);assert v;return ' '.join(map(str,[len(v),*(k for t in v for k in t)]))
 with out.open('wb')as raw,gzip.GzipFile(filename='',fileobj=raw,mode='wb',mtime=0,compresslevel=6)as g:
  wr(g,'FMMQ1 %d %d %d %d'%(A,s,B,active))
  for l in range(L):
   for n,d,r0,r1,r2 in T:
    x2=out_factor(l,r2)
    if not x2:continue
    x0,x1=defaultdict(int),defaultdict(int)
    for key,w in r0.items():
     i,j=divmod(key,s);i,_=coord(l,i,0);i,h=divmod(i,u)
     for I,z in P0[l][i]:x0[(I*u+h)*s+j]+=w*z
    for key,w in r1.items():
     j,k=divmod(key,C);_,k=coord(l,0,k);k,h=divmod(k,v)
     for K,z in Q0[l][k]:x1[j*B+K*v+h]+=w*z
    wr(g,f'{n} {d} {enc(x0)} {enc(x1)} {enc(x2)}')
 return dict(target=[A,s,B],products=active,preprune_products=L*rank,gauge=G,sha256_raw=H.hexdigest())
if __name__=='__main__':print(json.dumps(run(*map(Path,sys.argv[1:4]),int(sys.argv[4]),Path(sys.argv[5]) if len(sys.argv)>5 else None),indent=2))
