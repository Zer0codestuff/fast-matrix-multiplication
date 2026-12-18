"""Reduce a rational witness modulo a good prime and recompress factors in F_p."""
from collections import defaultdict,Counter
from pathlib import Path
from fractions import Fraction as F
import json,sys
from C22_pair_optimize import BASE,wire_read
from lita_exact_block_rank import dense,write

def reps(x,p):
 return x if x<=p//2 else x-p

def norm(X,p):
 X={k:v%p for k,v in X.items() if v%p}
 if not X:return (),0
 b=X[min(X)];z=pow(b,-1,p);return tuple(s for k,v in sorted(X.items()) for s in (k,reps(v*z%p,p))),b

def add(X,Y,w,p):
 for k,v in Y.items():
  z=(X.get(k,0)+w*v)%p
  if z:X[k]=z
  else:X.pop(k,None)

def chart(data,p):
    B=[];cc=[];P=[]
    for r in data:
        x={k:v%p for k,v in r.items() if v%p};c={}
        for k,v in enumerate(B):
            a=x.get(P[k],0)
            if a:
                c[k]=a;add(x,v,-a,p)
        if x:
            j=min(x);a=x[j];P.append(j);c[len(B)]=a;ai=pow(a,-1,p);B.append({h:q*ai%p for h,q in x.items()})
        cc.append(c)
    return B,cc

def block(D,ax,p):
 u,v=(ax+1)%3,(ax+2)%3;B,bc=chart([dense(r[1+u]) for r in D],p);C,cc=chart([dense(r[1+v]) for r in D],p)
 if min(len(B),len(C))==len(D):return D
 H=[{} for _ in B]
 for r,U,V in zip(D,bc,cc):
  for i,k in U.items():add(H[i],V,(r[0]*k)%p,p)
 Y,yc=chart(H,p);assert len(Y)<len(D);ans=[]
 for k,W in enumerate(Y):
  q={};s={}
  for j,T in enumerate(yc):
   if k in T:add(q,B[j],T[k],p)
  for j,x in W.items():add(s,C[j],x,p)
  q,a=norm(q,p);s,b=norm(s,p);assert a and b
  T=[None,None,None];T[ax],T[u],T[v]=D[0][ax+1],q,s;ans.append((reps(a*b%p,p),*T))
 return ans

def full(R,p):
 steps=[]
 while True:
  old=len(R)
  for a in range(3):
   G=defaultdict(list)
   for r in R:G[r[a+1]].append(r)
   T=[];h=Counter()
   for q in G.values():
    Q=block(q,a,p) if len(q)>1 else q
    if len(Q)<len(q):h[str((len(q),len(Q)))]+=1
    T.extend(Q)
   if len(T)<len(R):steps.append(dict(axis=a,old=len(R),new=len(T),hist=dict(h)))
   R=T
  if len(R)==old:return R,steps

def run(path,p):
 ds,D=wire_read(path);R=[];empty=[]
 for i,row in enumerate(D):
  w,*T=row;assert w.denominator%p,(path.name,p,i);w=w.numerator*pow(w.denominator,-1,p)%p;Z=[]
  for g in T:
   h,a=norm(dense(g),p);Z.append(h);w=w*a%p
  if w:R.append((reps(w,p),*Z))
  else:empty.append(i)
 Q,log=full(R,p);S='x'.join(map(str,ds));out=BASE/f'{S}_m{len(Q)}_C22_reduced_F{p}.txt.gz';
 if not out.exists():write(out,ds,Q)
 info=dict(input=path.name,p=p,rank_old=len(D),rank_new=len(Q),empty=empty,passes=log,output=out.name)
 (BASE/f'C-FMM-33-reduced-F{p}-{S}.json').write_text(json.dumps(info,indent=2)+'\n');print(info,flush=True)

if __name__=='__main__':
 for p in sys.argv[2:]:run(Path(sys.argv[1]),int(p))
