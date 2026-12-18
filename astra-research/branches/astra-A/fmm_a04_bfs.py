"""Finite breadth-first closure of directed collision-creating rational flips."""
from fmm_a03_targeted_flips import *
import struct

MEM={}
CANO={}
def canon(v):
    row=CANO.get(id(v))
    if row is not None:return row[1:]
    f=next(x for x in v if x)
    seq=tuple((i,q/f) for i,q in enumerate(v) if q)
    CANO[id(v)]=(v,f,seq)
    return f,seq

def key(T):
  hist=[]
  for t in T:
    row=MEM.get(id(t))
    if row is None:
      f,a=canon(t[0]);g,b=canon(t[1]);h,c=canon(t[2]);
      r=hashlib.sha256(repr((a,b,c,f*g*h)).encode()).digest()
      MEM[id(t)]=t,r
    else:r=row[1]
    hist.append(r)
  return hashlib.sha256(b''.join(sorted(hist))).hexdigest()

def facts(T,touch):
    """Parent states are unmergeable; any merge touches a changed term."""
    for i in touch:
      term=T[i]
      for k in range(3):
        x,y=(k+1)%3,(k+2)%3
        p,xx=canon(term[x]);q,yy=canon(term[y])
        for j,t in enumerate(T):
          if j==i:continue
          f,zz=canon(t[x])
          if zz!=xx:continue
          g,ww=canon(t[y])
          if ww!=yy:continue
          z=add(term[k],T[j][k],p*q,f*g)
          w=[None]*3;w[k],w[x],w[y]=z,sc(term[x],1/p),sc(term[y],1/q)
          V=[t for ix,t in enumerate(T) if ix not in (i,j)]
          if any(z):V.append(tuple(w))
          return V
def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('output',type=Path)
  p.add_argument('--depth',type=int,default=2);p.add_argument('--seconds',type=int,default=80)
  a=p.parse_args();assert 1<=a.depth<=3 and 10<=a.seconds<=250
  now=time.monotonic(); shape,T=data(a.input)
  Q=[(T,[])];seen={key(T)};level=[]
  complete=True; first=True
  for d in range(a.depth):
    out=[];counts=Counter()
    for Z,ev in Q:
      if time.monotonic()-now>a.seconds:
        complete=False;break
      N,stats=inspect(Z);counts['directed_transitions']+=len(N);counts['expanded_schemes']+=1
      for k,u,v,x in N:
        V=flipped(Z,k,u,v,x);h=key(V)
        if h in seen:continue
        seen.add(h);counts['new_schemes']+=1
        ev0=ev+[[k,u,v,str(x)]]
        J=facts(V,(u,v))
        if J:return save(shape,J,T,a.output,dict(path=ev0,depth=d+1),dict(counts))
        if d+1<a.depth:out.append((V,ev0))
    level.append(dict(counts))
    print(d+1,counts,'seconds',round(time.monotonic()-now,2),flush=True)
    if not complete:break
    Q=out
    if not Q:break
  report=dict(format=shape,old_rank=len(T),new_rank=None,stats=level,complete=complete,
              coverage='directed collision-creating single rational flips, followed by immediate two-factor merge',
              input_sha256=hashlib.sha256(a.input.read_bytes()).hexdigest())
  with a.output.open('x') as q:json.dump(report,q,indent=2);q.write('\n')
  print(report)
if __name__=='__main__':main()
