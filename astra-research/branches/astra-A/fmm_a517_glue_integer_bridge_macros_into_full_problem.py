"""Glue genuinely mixed integer macro states to all 253 untouched original products, then test cross-seam contacts."""
from pathlib import Path
from itertools import product,combinations
from functools import reduce
from math import gcd
import argparse,json,collections,hashlib
from fmm_a507_integer_macro_linear_lift_independent import expand

def norm(x):
 c=reduce(gcd,x,0);assert c;v=next(y for y in x if y);return tuple(z//(c if v>0 else -c)for z in x)

def matvec(C,x):return tuple(sum(a*b for a,b in zip(u,x))for u in zip(*C))

def pc(X):return sum(u==v for u,v in zip(X[0],X[1]))

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('logs',nargs='+',type=Path);p.add_argument('--max-macro',type=int,default=63);a=p.parse_args();d=json.loads(a.source.read_bytes());T=json.loads(Path(d['base']).read_bytes());K=json.loads(Path(d['source']).read_bytes());D=[[[int(p)for p in x]for x in r]for r in d['global_lift']];P=set(i for q in K['cores']for i in q['slots']);assert len(P)==60;O=list(zip(*(T[x]for x in 'uvw')));M=[O[i]for i in sorted(P)];E=expand(M);R=[x for i,x in enumerate(O)if i not in P];U=[tuple(norm(y)for y in x)for x in R];
 O0=expand(O);W=[]
 for seq,f0 in enumerate(a.logs):
  L=f0.read_text().splitlines();
  for k,l in enumerate(L):
   if not l.startswith(('RANK_MAX_MIXED ','WIN ','NEW_MIXED ')):continue
   n=int(l.split()[1]);
   if n>a.max_macro:continue
   X=[];C=[]
   for q in L[k+1:k+1+n]:
    z=list(map(int,q.split()));assert len(z)==82;c=z[0];u=z[1:25];v=z[28:55];w=z[55:79];
    b=lambda x:tuple(i for i in range(4)if any(x[6*i:6*i+6]));B=(b(u),b(w));C.append(B);X.append((tuple(c*y for y in matvec(D[2],w)),matvec(D[1],v),matvec(D[0],u)));
   assert expand(X)==E;F=X+R;assert expand(F)==O0;V=[tuple(norm(y)for y in x)for x in X];
   edges=[(i,j,tuple(k for k in range(3)if v[k]==u[k]))for i,v in enumerate(V)for j,u in enumerate(U)if any(v[k]==u[k] for k in range(3))];
   mixed=set(i for i,B0 in enumerate(C)if len(B0[0])>1 or len(B0[1])>1);B1=[e for e in edges if e[0]in mixed];S=collections.Counter(tuple(z)for i,j,z in edges);A=collections.Counter(tuple(z)for i,j,z in B1);
   fn=a.out.with_name(a.out.stem+f'-log{seq}-macro{n}-FULL-RANK{n+253}.json');
   with fn.open('x')as fp:json.dump(dict(n=T['n'],m=len(F),**{c:[x[i]for x in F]for i,c in enumerate('uvw')}),fp,separators=(',',':'));fp.write('\n');
   q=dict(path=str(fn),log=str(f0),macro=n,full=n+253,mixed_terms=sorted(mixed),actual_cross_axis_edges=edges,cross_stats=[[k,v]for k,v in S.items()],mixed_cross_stats=[[k,v]for k,v in A.items()],mixed_cross_edges=B1,sha256=hashlib.sha256(fn.read_bytes()).hexdigest());W.append(q);print(f0.name,n,len(edges),len(B1),q['mixed_cross_stats'],flush=True)
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),records=W,scope='Every signed mixed macro result is expanded in the full actual scalar tensor. Same-factor contacts use exact primitive integer lines across the macro/residual seam; pure and actual mixed macros distinguished. No claim that these contacts suffice to reduce rank.'),f,separators=(',',':'));f.write('\n')
if __name__=='__main__':main()
