"""Find an exact rank drop from simultaneous extraction in same-mode groups."""
import argparse,gzip,json,sys,hashlib,time,os
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict,Counter
from itertools import combinations

MODE=('u','v','w')
P=int(os.environ.get("FMM_PRIME","65521"))
assert P in (65521,65537)

def calc_mod(x):
    return int(x.numerator*pow(x.denominator,-1,P)%P)

def data(path):
    if path.suffix=='.gz':
       s=gzip.decompress(path.read_bytes()); rows=s.splitlines()
       fmt,*d=rows[0].decode().split();assert fmt=='FMMQ1'
       m,n,p,R=map(int,d);shape=(m,n,p); dims=(m*n,n*p,p*m)
       Y=[]
       for l in rows[1:]:
          u=list(map(int,l.split()));q=F(u[0],u[1]);pos=2;T=[]
          for dim in dims:
            z=[F(0)]*dim;siz=u[pos];pos+=1
            for _ in range(siz):
              i,v=u[pos:pos+2];pos+=2;z[i]=F(v)
            T.append(tuple(z))
          assert pos==len(u)
          T[-1]=sc(T[-1],q);Y.append(tuple(T))
    else:
       J=json.loads(path.read_bytes());shape=tuple(J['n']);R=J['m']
       Y=[tuple(tuple(map(F,t)) for t in s) for s in zip(*(J[k] for k in MODE))]
    assert len(Y)==R and all(any(v) for t in Y for v in t)
    return shape,Y

def sc(x,c):return tuple(c*v for v in x)
def add(x,y,a=1,b=1):return tuple(a*v+b*w for v,w in zip(x,y))
def mix(xs,a):
    y=(F(0),)*len(xs[0])
    for x,c in zip(xs,a):
      if c:y=add(y,x,b=c)
    return y
def ip(x,y):return sum(u*v for u,v in zip(x,y))

def model(xs,mod=False,want=True):
    dim=len(xs[0]); n=len(xs);basis={};deps=[]
    for j,x0 in enumerate(xs):
       x=list(x0);u=[0 if mod else F(0)]*n;u[j]=1 if mod else F(1)
       for i,(v,w) in basis.items():
          c=x[i]
          if c:
            if mod:
              for k in range(i,dim):x[k]=(x[k]-c*v[k])%P
              if want:
                for k in range(n):u[k]=(u[k]-c*w[k])%P
            else:
              for k in range(i,dim):x[k]-=c*v[k]
              if want:
                for k in range(n):u[k]-=c*w[k]
       i=next((k for k,xv in enumerate(x) if xv),None)
       if i is None:
         if not want:return True
         deps.append(tuple(u));continue
       if mod:
         a=pow(x[i],-1,P);x=[v*a%P for v in x];u=[v*a%P for v in u] if want else u
       else:
         a=1/x[i];x=[v*a for v in x];u=[v*a for v in u] if want else u
       basis[i]=(x,u)
    return deps if want else False

def sm(x):return sum((1<<i) for i,a in enumerate(x) if a)
def gm(xs):
    mask=0
    for v in xs:mask|=sm(v)
    return mask

def criterion(A,B,t,r):
    m0=[[ip(u[:t],v[:t]) for v in B] for u in A]
    m1=[[ip(u[t:],v[t:]) for v in B] for u in A]
    a0=next((i for i,row in enumerate(m0) if any(row)),None)
    a1=next((i for i,row in enumerate(m1) if any(row)),None)
    if a0 is None or a1 is None:return
    q=next(c for c in (0,1,2) if any(add(m0[a0],m0[a1],b=c)) and any(add(m1[a0],m1[a1],b=c)))
    g=add(A[a0],A[a1],b=q)
    h0,h1=add(m0[a0],m0[a1],b=q),add(m1[a0],m1[a1],b=q)
    b0=next(i for i,v in enumerate(h0) if v);b1=next(i for i,v in enumerate(h1) if v)
    v=next(c for c in (0,1,2) if h0[b0]+c*h0[b1] and h1[b0]+c*h1[b1])
    h=add(B[b0],B[b1],b=v)
    return g[:t],g[t:],h[:t],h[t:]

def remainder(B,C,b,bet,gam):
    v=ip(bet,gam);assert v
    p=next(j for j,x in enumerate(bet) if x)
    return [(add(B[j],b,b=-gam[j]/v),add(C[j],C[p],b=-bet[j]/bet[p])) for j in range(len(B)) if j!=p]

def main(path,out,seconds):
  start=time.monotonic(); shape,T=data(path);R=len(T)
  K=[list(t) for t in T]; ans={}
  for k in range(3):
    i,j=(k+1)%3,(k+2)%3
    d=defaultdict(list)
    for n,r in enumerate(T):
      alfa=next(x for x in r[k] if x)
      d[sc(r[k],1/alfa)].append((n,r[i],sc(r[j],alfa)))
    g=[]
    for a,r in d.items():
      ids,B,C=zip(*r);Bm=[tuple(map(calc_mod,t)) for t in B];Cm=[tuple(map(calc_mod,t)) for t in C]
      bbad=model(Bm,True,False);cbad=model(Cm,True,False)
      if bbad or cbad:
        z=model(B if bbad else C)
        # A low-rank group is itself an improvement. Save enough to reconstruct,
        # rather than dividing by a modular pivot that may vanish over Q.
        if z:
          u=z[0]; p=next(n for n,v in enumerate(u) if v);Z=[]
          for j2,t0 in enumerate(T):
            if j2 not in ids:Z.append(t0)
          for j2,(bb,cc) in enumerate(zip(B,C)):
            if j2==p:continue
            if bbad:cc=add(cc,C[p],b=-u[j2]/u[p])
            else:bb=add(bb,B[p],b=-u[j2]/u[p])
            z0=[None]*3;z0[k]=a;z0[i]=bb;z0[j]=cc
            if all(any(v) for v in z0):Z.append(tuple(z0))
          return save(shape,Z,T,out,dict(mode=k,ids=ids,group_defect=True),ans)
      g.append((a,ids,B,C,Bm,Cm,gm(B),gm(C),not bbad,not cbad))
    stats=Counter(groups=len(g),max_group_size=max(len(r[1]) for r in g))
    for L,Q in combinations(g,2):
      a,id0,B,C,Bm,Cm,bs0,cs0,bok0,cok0=L
      z,id1,E,H,Em,Hm,bs1,cs1,bok1,cok1=Q
      t,r=len(id0),len(id1); stats['all_group_pairs']+=1
      if not(bs0&bs1 and cs0&cs1):continue
      if t==1 and (bs0&bs1!=bs0 or cs0&cs1!=cs0):continue
      if r==1 and (bs0&bs1!=bs1 or cs0&cs1!=cs1):continue
      if t==r==1 and (bs0!=bs1 or cs0!=cs1):continue
      stats['after_support']+=1
      # Intersection via kernel of concatenation with negative columns.
      if bok0 and bok1 and not model(Bm+[tuple(-w%P for w in y) for y in Em],True,False):continue
      if cok0 and cok1 and not model(Cm+[tuple(-w%P for w in y) for y in Hm],True,False):continue
      stats['after_modular']+=1
      X=model(list(B)+[sc(y,-1) for y in E])
      Y=model(list(C)+[sc(y,-1) for y in H])
      if not X or not Y:continue
      stats['both_exact_intersections']+=1
      sig=criterion(X,Y,t,r)
      if not sig:
        stats['bilinear_pairing_obstructed']+=1;continue
      b0,b1,c0,c1=sig
      b=mix(B,b0); c=mix(C,c0);assert b==mix(E,b1) and c==mix(H,c1)
      mt=add(a,z,1/ip(b0,c0),1/ip(b1,c1))
      Z=[t0 for j2,t0 in enumerate(T) if j2 not in id0+id1]
      def put(x,y,z):
        z0=[None]*3;z0[k]=x;z0[i]=y;z0[j]=z
        if all(any(v) for v in z0):Z.append(tuple(z0))
      for x,bb,cc,be,ga in ((a,B,C,b0,c0),(z,E,H,b1,c1)):
        for y,w in remainder(bb,cc,b,be,ga):put(x,y,w)
      put(mt,b,c)
      return save(shape,Z,T,out,dict(mode=k,ids=[id0,id1],coordinates=[[str(x) for x in a0] for a0 in sig]),ans)
    assert time.monotonic()-start<seconds
    ans[str(k)]=dict(stats)
  report=dict(format=shape,old_rank=R,new_rank=None,prime=P,stats=ans,coverage='all same-mode group pairs',input_sha256=hashlib.sha256(path.read_bytes()).hexdigest())
  with out.open('x') as q:json.dump(report,q,indent=2);q.write('\n')
  print(report)
def save(shape,Z,T,out,cert,stats):
  assert len(Z)<len(T)
  d=dict(n=shape,m=len(Z))
  def f(x):return int(x) if x.denominator==1 else str(x)
  for i,key in enumerate(MODE):d[key]=[[f(v) for v in t[i]] for t in Z]
  Fp=out.with_name(out.stem+'-scheme.json')
  with Fp.open('x') as q:json.dump(d,q,separators=(',',':'));q.write('\n')
  rep=dict(format=shape,old_rank=len(T),new_rank=len(Z),certificate=cert,stats=stats,scheme=str(Fp),verification='pending independent Brent verifier')
  with out.open('x') as q:json.dump(rep,q,indent=2);q.write('\n')
  print(rep)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('output',type=Path);p.add_argument('--seconds',type=int,default=90);a=p.parse_args()
 assert 1<=a.seconds<=240
 main(a.input,a.output,a.seconds)
