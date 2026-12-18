"""Parity certificate and exact signing attempt for 313-term binary supports."""
from fmm_a01_extract import *
from itertools import product
from math import prod

def encode(T,shape):
    M,N,P0=shape;ds=[M*N,N*P0,P0*M]
    row={};var=[];gauges=[]
    def active(v,k,r):
       W=[]
       for i,x in enumerate(v):
          assert x.denominator%2
          if x.numerator%2:
             W.append((i,len(var)+1));var.append((r,k,i))
       if k<2 and W:gauges.append(W[0][1])
       return W
    for r,t in enumerate(T):
       for (a,i),(b,j),(c,k) in product(*(active(v,q,r) for q,v in enumerate(t))):
          x=(a*ds[1]+b)*ds[2]+c
          row.setdefault(x,[]).append((i,j,k))
    def goal(x):
       a,b=divmod(x,ds[1]*ds[2]);b,c=divmod(b,ds[2])
       return int(a%N==b//P0 and b%P0==c//M and c%M==a//N)
    W=[]
    for i,q in sorted(row.items()):
       rhs=goal(i)
       assert len(q)%2==rhs
       neg=(len(q)-rhs)//2
       m=neg%2
       for x,y,z in q:m^=(1<<x)^(1<<y)^(1<<z)
       W.append((i,m,q,neg))
    return var,W,gauges
def elim(W,g):
    R={};V=[(1<<p,None) for p in g]+[(m,i) for i,m,*_ in W];agree=[]
    for n,(w,i) in enumerate(V):
       v=1<<n
       while w>1:
          z=w&~1;j=(z&-z).bit_length()-1
          if j not in R:R[j]=(w,v);break
          q,r=R[j];w^=q;v^=r
       else:
          if w==1:
             ls=[]
             while v:
                 q=v&-v;v^=q;j=q.bit_length()-1;ls.append(j)
             return R,ls,V
    return R,[],V
def exact_or_sat(W,R,var,C):
    def one(mask):return mask.bit_count()%2
    m=0
    for k,(v,_) in sorted(R.items(),reverse=True):
       m|=(one(v&(m|1)))<<k
    def read(w):return all(sum(((w>>a)^(w>>b)^(w>>c))&1 for a,b,c in z)==n for _,_,z,n in W)
    if read(m):return dict(status='exact parity particular'),m
    if not C:return dict(status='parity feasible; no exact search requested'),None
    import z3
    F0={p for p in range(1,len(var)+1) if p not in R}
    V={i:z3.Bool(f'a{i}') for i in F0};H={}
    # Expand symbolic parities in all original sign bits. Parentheses are
    # shared by Z3, and rows of size 1 or 2 are already exact by parity.
    V[0]=z3.BoolVal(True)
    def xsum(L):
       if not L:return z3.BoolVal(False)
       z=L[0]
       for q in L[1:]:z=z3.Xor(z,q)
       return z
    masks={i:1<<i for i in F0};masks[0]=1
    for j,(u,_) in sorted(R.items(),reverse=True):
       v=u^(1<<j);w=0
       while v:
          b=v&-v;v^=b;i=b.bit_length()-1
          w^=masks[i]
       masks[j]=w
    def expr(a):
       if a not in H:
          q=a;z=[]
          while q:
             b=q&-q;q^=b;z.append(V[b.bit_length()-1])
          H[a]=xsum(z)
       return H[a]
    S=z3.Solver();S.set(timeout=C*1000)
    for i,_,q,n in W:
       if len(q)<=2:continue
       z=[expr(masks[a]^masks[b]^masks[c]) for a,b,c in q]
       S.add(z3.PbEq([(u,1) for u in z],n))
    a=S.check();out=dict(status=str(a),selector_variables=len(F0),timeout_seconds=C)
    if a==z3.sat:
       h=S.model();u=1
       for p in F0:
          if z3.is_true(h.eval(V[p],model_completion=True)):u|=1<<p
       w=sum(one(v&u)<<i for i,v in masks.items() if i)
       assert read(w);return out,w
    if a==z3.unknown:out['reason_unknown']=S.reason_unknown()
    return out,None
def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('output',type=Path)
  p.add_argument('--seconds',type=int,default=0);p.add_argument('--no-gauge',action='store_true')
  a=p.parse_args();sh,T=data(a.input)
  var,W,G=encode(T,sh)
  if a.no_gauge:G=[]
  R,C,V=elim(W,G)
  out=dict(format=sh,rank=len(T),sign_variables=len(var),active_brent_equations=len(W),arity_histogram=Counter(len(z) for i,m,z,n in W),
           pivot_rank=len(R),gauges=len(G))
  if C:
      r=0
      for j in C:r^=V[j][0]
      assert r==1
      out['certificate']=dict(eq_ids=[V[j][1] for j in C if V[j][1] is not None],gauge_vars=[G[j] for j in C if j<len(G)],
                              uses_gauges=any(j<len(G) for j in C))
      out['signing_status']='parity-unsatisfiable'
  else:
      more,Z=exact_or_sat(W,R,var,a.seconds);out.update(more)
      if Z is not None:
         S=[[list(0 for x in v) for v in t] for t in T]
         for z,(r,k,i) in enumerate(var,1):S[r][k][i]=-1 if (Z>>z)&1 else 1
         from fmm_a03_targeted_flips import render
         fname=a.output.with_name(a.output.stem+'-EXACT-scheme.json');render(sh,S,fname);out['scheme']=str(fname)
  with a.output.open('x') as q:json.dump(out,q,indent=2);q.write('\n')
  print({k:v if k!='certificate' else (len(v['eq_ids']),len(v['gauge_vars'])) for k,v in out.items()},flush=True)
if __name__=='__main__':main()
