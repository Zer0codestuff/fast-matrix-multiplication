"""Find short three-column quotient circuits and exact integer cancellation."""
from fmm_a163_native314_sparse_triple_exchange import *
import subprocess
from random import Random
from itertools import product

def triple(v,p=None):
    a,b,c=v
    for i,j in combinations(sorted(set(a)|set(b)),2):
        x=a.get(i,0)*b.get(j,0)-a.get(j,0)*b.get(i,0)
        if p:x%=p
        if not x:continue
        y=b.get(i,0)*c.get(j,0)-b.get(j,0)*c.get(i,0)
        z=a.get(j,0)*c.get(i,0)-a.get(i,0)*c.get(j,0)
        if p:
            a0=y*pow(x,-1,p)%p;b0=z*pow(x,-1,p)%p
            if all((a0*a.get(k,0)+b0*b.get(k,0)+c.get(k,0))%p==0 for k in a.keys()|b.keys()|c.keys()):
                return a0,b0,1
        else:
            a0=F(y,x);b0=F(z,x)
            if all(a0*a.get(k,0)+b0*b.get(k,0)+c.get(k,0)==0 for k in a.keys()|b.keys()|c.keys()):
                return a0,b0,F(1)
        return None
def main():
  import argparse
  p=argparse.ArgumentParser()
  p.add_argument('native',type=Path);p.add_argument('output',type=Path);p.add_argument('--donors',type=Path,nargs='+',required=True)
  p.add_argument('--inserted',type=Path,nargs='*',default=[]);p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
  sh,T=data(a.native);B=[primitive_triple(t) for t in T];L=[w for w,q in B];old=set(L)
  U=set()
  for f in a.donors:
      s,V=srcdata(f);assert s==sh;U.update(primitive_triple(t)[0] for t in V)
  for f in a.inserted:
      Q=json.loads(f.read_bytes())
      for r in Q['results']:
          for t,c,x in r.get('inserted',[]):U.add(tuple(tuple(map(int,v)) for v in t))
  D=sorted(U-old);now=time.monotonic();p0=65521;rng=Random(55019)
  E=Elim([rep(v,sh,p0) for v in L],p0)
  V=[E.reduce(rep(x,sh,p0))[0] for x in D];assert all(V)
  H=defaultdict(list)
  for i,v in enumerate(V):H[modc(v,p0)].append(i)
  K=list(H.values());Y=[V[z[0]] for z in K];nY=len(Y)
  for i in range(10):
      u=[[rng.randrange(p0) for _ in range(prod([len(x) for x in D[0]]))] for j in range(3)]
      R=[tuple(sum(a[t]*q for t,q in v.items())%p0 for a in u) for v in Y]
      if all(any(v) for v in R) and len({modc(dict(enumerate(v)),p0) for v in R})==len(R):break
  else:raise RuntimeError('No collision-free random projection')
  x=f'{len(R)} {p0}\n'+'\n'.join(' '.join(map(str,v)) for v in R)+'\n'
  Z=subprocess.run(['./tmp/a165_linehash'],input=x,text=True,capture_output=True,check=True)
  C=[];hs=0
  for s in Z.stdout.splitlines():
      O=list(map(int,s.split()));hs+=1
      for I in combinations(O,3):
         q=triple([Y[i] for i in I],p0)
         if q and all(q):C.append(I)
  C=sorted(set(C));print('donor quotient classes',nY,'plane hash buckets',hs,'true modular collinearities',len(C),flush=True)
  Aq=Elim([rep(v,sh) for v in L]);RR={};top=[];count=Counter();win=None;heuristic_q=None;complete=True
  def get(i):
      if i not in RR:RR[i]=Aq.reduce(rep(D[i],sh),trace=True)
      return RR[i]
  for I in C:
      if time.monotonic()-now>a.seconds:complete=False;break
      if not triple([get(K[i][0])[0] for i in I]):continue
      count['exact_lines']+=1
      for J in product(*(K[i] for i in I)):
         R=[get(i) for i in J]
         X=triple([v for v,w in R]);assert X and all(X)
         q={}
         for c0,(x,y) in zip(X,R):Aq.axpy(q,y,c0)
         count['exact_triples']+=1
         A0=Counter(B[i][1]/u for i,u in q.items() if u)
         for scale,m in A0.items():
            r=len(T)+3-m
            inte=all((scale*z).denominator==1 for z in X) and all((B[i][1]-scale*u).denominator==1 for i,u in q.items())
            top.append((r,inte,J,list(map(str,X)),str(scale),m))
            if r>313 or (not inte and heuristic_q is not None):continue
            R0=[(t,c-scale*q.get(i,0)) for i,(t,c) in enumerate(B)]
            R0.extend((D[i],scale*x) for i,x in zip(J,X))
            V0=[(tuple(map(F,a)),tuple(map(F,b)),tuple(c*F(x) for x in d)) for (a,b,d),c in R0 if c]
            assert len(V0)==r
            f=a.output.with_name(a.output.stem+('-EXACT-integer-scheme.json' if inte else '-rational-scheme.json'));render(sh,V0,f)
            if inte:win=str(f);break
            heuristic_q=str(f)
         if win:break
      if win:break
  with a.output.open('x') as q:json.dump(dict(format=sh,input_rank=len(T),donors=len(D),quotient_classes=nY,
     compressed_hash_projection_projectively_injective=True,repeated_plane_buckets=hs,exact_modular_class_triples=len(C),exact=count,
     best_cases=sorted(top,key=lambda z:(z[0],not z[1],z[2]))[:28],complete=complete,
     explicit_integer_win=win,rational_candidate=heuristic_q,
     scope='All triple circuits with pairwise projectively distinct quotient images modulo 65521. Exact rational lifts and integral cancellation checked. Potential extra degeneracies need separate one/two-donor treatment.'),q,indent=2);q.write('\n')
  print(dict(exact=count,best=min((z[0] for z in top),default=None),complete=complete,integer=win,rational=heuristic_q),flush=True)
if __name__=='__main__':
    from math import prod
    main()
