"""One/two full-triple donors tested in the quotient of the 314 native products."""
from fmm_a06_quotient_flip import Elim
from fmm_a162_rational_rescaling_pool import *
from fmm_a03_targeted_flips import render
from fractions import Fraction as F

def rep(t,sh,q=None):
    S={e:c for e,c in sp((t,1),sh)}
    return {i:F(v) for i,v in S.items()} if q is None else {i:v%q for i,v in S.items() if v%q}
def modc(v,p):
    if not v:return None
    h=min(v);u=pow(v[h],-1,p)
    return tuple(sorted((i,x*u%p) for i,x in v.items()))
def qc(v):
    if not v:return None
    j=min(v);return tuple(sorted((i,x/v[j]) for i,x in v.items()))
def exact(base,V,I,p,caches):
    a=Elim([rep(v,p) for v,g in base])
def main():
  import argparse
  p=argparse.ArgumentParser()
  p.add_argument('native',type=Path);p.add_argument('output',type=Path);p.add_argument('--donors',type=Path,nargs='+',required=True)
  p.add_argument('--inserted',type=Path,nargs='*',default=[]);p.add_argument('--seconds',type=int,default=80)
  a=p.parse_args()
  sh,T=data(a.native);B=[primitive_triple(t) for t in T];L=[w for w,q in B];old=set(L)
  U=set()
  for f in a.donors:
      s,V=srcdata(f);assert s==sh;U.update(primitive_triple(t)[0] for t in V)
  for f in a.inserted:
      Q=json.loads(f.read_bytes())
      for r in Q['results']:
          for t,c,x in r.get('inserted',[]):U.add(tuple(tuple(map(int,v)) for v in t))
  D=sorted(U-old);now=time.monotonic();basis={};sig=[]
  for p0 in (65521,65537):
     A0=Elim([rep(t,sh,p0) for t in L],p0)
     sig.append([modc(A0.reduce(rep(t,sh,p0))[0],p0) for t in D]);print(p0,len(D),flush=True)
     assert time.monotonic()-now<a.seconds
  H=defaultdict(list);O=[]
  for i,key in enumerate(zip(*sig)):
      if key==(None,None):O.append((i,))
      elif all(k is not None for k in key):H[key].append(i)
  for V in H.values():
      if len(V)>1:O.extend(combinations(V,2))
  print('modular candidates',Counter(map(len,O)),flush=True)
  Aq=Elim([rep(t,sh) for t in L]);C={}
  def get(i):
      if i not in C:C[i]=Aq.reduce(rep(D[i],sh),trace=True)
      return C[i]
  top=[];count=Counter();win=None;heuristic_q=None;complete=True
  for I in O:
      if time.monotonic()-now>=a.seconds:complete=False;break
      X,Y=get(I[0]);R={k:-v for k,v in Y.items()};alpha=F(0)
      if len(I)==1:
         if X:continue
      else:
         U,V=get(I[1])
         if not X or not U or qc(X)!=qc(U):continue
         k=min(X);alpha=-X[k]/U[k]
         Aq.axpy(R,V,alpha)
      count[len(I)]+=1
      if not R:continue
      H0=Counter(B[i][1]/u for i,u in R.items() if u)
      for q,n in H0.items():
          r=len(T)+len(I)-n
          integer=(q.denominator==1 and (q*alpha).denominator==1 and all((B[i][1]-q*u).denominator==1 for i,u in R.items()))
          top.append((r,integer,I,str(q),str(alpha),n))
          if r>313 or (not integer and heuristic_q is not None):continue
          Q=[(t,c-q*R.get(i,0)) for i,(t,c) in enumerate(B)]
          Q.extend(zip([D[i] for i in I],(q,q*alpha)))
          V=[(tuple(map(F,a)),tuple(map(F,b)),tuple(c*F(x) for x in d)) for (a,b,d),c in Q if c]
          assert len(V)==r
          f=a.output.with_name(a.output.stem+('-EXACT-integer-scheme.json' if integer else '-rational-candidate.json'))
          render(sh,V,f)
          if integer:win=str(f);break
          heuristic_q=str(f)
      if win:break
  with a.output.open('x') as q:json.dump(dict(format=sh,input_rank=len(T),donors=len(D),double_prime_candidates=Counter(map(len,O)),
      exact_quotient_matches=count,best_cases=sorted(top,key=lambda z:(z[0],not z[1],z[2]))[:28],complete=complete,
      explicit_integer_win=win,rational_candidate=heuristic_q,
      scope='For this old integer product basis, all one/two tested new donor directions whose exact sum lies in the full native triple space. Integers must preserve all original coefficient integrality.'),q,indent=2);q.write('\n')
  print(dict(matches=count,best=min((z[0] for z in top),default=None),complete=complete,integer=win,rational=heuristic_q),flush=True)
if __name__=='__main__':main()
