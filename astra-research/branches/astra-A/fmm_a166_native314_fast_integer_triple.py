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
  p.add_argument('--inserted',type=Path,nargs='*',default=[]);p.add_argument('--seconds',type=int,default=80);p.add_argument('--start-line',type=int,default=0);a=p.parse_args()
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
      if all(any(v) for v in R) and len({modc({j:x for j,x in enumerate(v) if x},p0) for v in R})==len(R):break
  else:raise RuntimeError('No collision-free random projection')
  x=f'{len(R)} {p0}\n'+'\n'.join(' '.join(map(str,v)) for v in R)+'\n'
  Z=subprocess.run(['./tmp/a165_linehash'],input=x,text=True,capture_output=True,check=True)
  C=[];hs=0
  for s in Z.stdout.splitlines():
      O=list(map(int,s.split()));hs+=1
      for I in combinations(O,3):
         q=triple([Y[i] for i in I],p0)
         if q and all(q):C.append(I)
  C=sorted(set(C));total_lines=len(C);C=C[a.start_line:];print('donor quotient classes',nY,'plane hash buckets',hs,'true modular collinearities',total_lines,'start',a.start_line,flush=True)
  Aq=Elim([rep(v,sh) for v in L]);RR={};top=[];count=Counter();win=None;heuristic_q=None;complete=True
  def get(i):
      if i not in RR:RR[i]=Aq.reduce(rep(D[i],sh),trace=True)
      return RR[i]
  def fmod(x):
      return x.numerator*pow(x.denominator,-1,p0)%p0
  cached={}
  for k in sorted({i for J in C for i in J}):
      indices=K[k]
      X=get(indices[0])[0];assert X
      j=next((i for i,z in X.items() if fmod(z)),None);assert j is not None
      Z=[]
      for i in indices:
          Y,R=get(i);c=Y.get(j,0)/X[j]
          assert c and fmod(c) and all(Y.get(h,0)==c*X.get(h,0) for h in X.keys()|Y.keys())
          S={h:-z/c for h,z in R.items()}
          M={h:fmod(z) for h,z in S.items()}
          Z.append((i,c,S,M))
      cached[k]=Z
  native=[int(v[1]) for v in B]
  for I in C:
      if time.monotonic()-now>a.seconds:complete=False;break
      q=triple([get(K[i][0])[0] for i in I])
      if not q:continue
      assert all(q);count['exact_lines']+=1
      m=[fmod(u) for u in q];assert all(m)
      W=[[(i,c,{h:q0*z for h,z in S.items()},{h:v*q1%p0 for h,v in M.items()}) for (i,c,S,M) in cached[k]]
         for k,q0,q1 in zip(I,q,m)]
      pairs0=[(a,b) for a,b in product(W[0],W[1])]
      for (a0,b0),c0 in product(pairs0,W[2]):
         L1,L2,L3=a0[3],b0[3],c0[3]
         if len(L1.keys()|L2.keys()|L3.keys())<4:continue
         count['exact_triples']+=1
         C0={}
         for w in (L1,L2,L3):
            for h,x in w.items():C0[h]=(C0.get(h,0)+x)%p0
         m0=Counter(native[h]*x%p0 for h,x in C0.items() if x)
         if not m0 or max(m0.values())<4:
            count['modular_integer_rejected']+=1;continue
         count['passing_integer_sieve']+=1
         beta={}
         for w in (a0[2],b0[2],c0[2]):
            for h,x in w.items():beta[h]=beta.get(h,0)+x
         A0=Counter(B[i][1]/u for i,u in beta.items() if u)
         J=tuple(w[0] for w in (a0,b0,c0));X=tuple(v/w[1] for v,w in zip(q,(a0,b0,c0)))
         for scale,mv in A0.items():
            r=len(T)+3-mv
            inte=all((scale*z).denominator==1 for z in X) and all((B[i][1]-scale*u).denominator==1 for i,u in beta.items())
            top.append((r,inte,J,list(map(str,X)),str(scale),mv))
            if r>313 or not inte:continue
            R0=[(t,c-scale*beta.get(i,0)) for i,(t,c) in enumerate(B)]
            R0.extend((D[i],scale*x) for i,x in zip(J,X))
            V0=[(tuple(map(F,a)),tuple(map(F,b)),tuple(c*F(x) for x in d)) for (a,b,d),c in R0 if c]
            assert len(V0)==r
            f=a.output.with_name(a.output.stem+'-EXACT-integer-scheme.json');render(sh,V0,f);win=str(f);break
         if win:break
      if win:break
  with a.output.open('x') as q:json.dump(dict(format=sh,input_rank=len(T),donors=len(D),quotient_classes=nY,
     compressed_hash_projection_projectively_injective=True,repeated_plane_buckets=hs,exact_modular_class_triples=total_lines,start_line=a.start_line,selected_range=len(C),exact=count,
     best_cases=sorted(top,key=lambda z:(z[0],not z[1],z[2]))[:28],complete=complete,
     explicit_integer_win=win,rational_candidate=heuristic_q,
     scope='All distinct-class rank-two quotient circuits modulo 65521, with transfer to every actual rational donor. Integer rank improvement needs >=4 cancellations of +/-1 old coefficients. All primitive donor directions and the modular pivot minor are 65521-integral; after normalizing the circuit on a unit, only a nonzero modular ratio can cancel an old slot at integer scalar.'),q,indent=2);q.write('\n')
  print(dict(exact=count,best=min((z[0] for z in top),default=None),complete=complete,integer=win,rational=heuristic_q),flush=True)
if __name__=='__main__':
    from math import prod
    main()
