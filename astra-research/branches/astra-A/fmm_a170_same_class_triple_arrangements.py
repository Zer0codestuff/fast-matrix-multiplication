"""Three new native-pool donors in the SAME rational quotient line."""
from fmm_a166_native314_fast_integer_triple import *
def modulo_lines(A,p):
    R=Counter()
    for a,b,q in A:
        a=a*q%p;b=b*q%p # q = +/-1, so division by q equals multiplication.
        if a or b:R[a,b]+=1
    H=defaultdict(set);L=list(R)
    for i,(a,b) in enumerate(L):
       for j in range(i):
          c,d=L[j];s=(a*d-b*c)%p
          if not s:continue
          q=pow(s,-1,p)
          x,y=(d-b)*q%p,(a-c)*q%p
          H[x,y].update((i,j))
    return max(max(R.values(),default=0),max((sum(R[L[j]] for j in z) for z in H.values()),default=0))
def exact_candidates(A):
    R=Counter()
    for a,b,c in A:
        if a or b:R[a/c,b/c]+=1
    H=defaultdict(set);L=list(R)
    for i,(a,b) in enumerate(L):
       for j in range(i):
          c,d=L[j];s=a*d-b*c
          if not s:continue
          x,y=(d-b)/s,(a-c)/s
          H[x,y].update((i,j))
    W=[(v,sum(R[L[j]] for j in S)) for v,S in H.items() if sum(R[L[j]] for j in S)>=4]
    return W,[u for u,n in R.items() if n>=4]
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
  D=sorted(U-old);now=time.monotonic();p0=65521
  E=Elim([rep(v,sh,p0) for v in L],p0)
  V=[E.reduce(rep(x,sh,p0))[0] for x in D];assert all(V)
  H=defaultdict(list)
  for i,v in enumerate(V):H[modc(v,p0)].append(i)
  K=[v for v in H.values() if len(v)>=3]
  print('nontrivial line groups',len(K),Counter(map(len,K)),flush=True)
  Aq=Elim([rep(v,sh) for v in L]);RR={};top=[];count=Counter();win=None;complete=True;unclosed=[]
  def get(i):
      if i not in RR:RR[i]=Aq.reduce(rep(D[i],sh),trace=True)
      return RR[i]
  def fmod(x):
      return x.numerator*pow(x.denominator,-1,p0)%p0
  for I in K:
      if time.monotonic()-now>a.seconds:complete=False;break
      X=get(I[0])[0];j=next(i for i,z in X.items() if fmod(z));Z=[]
      for i in I:
          Y,R=get(i);c=Y.get(j,0)/X[j]
          assert c and fmod(c) and all(Y.get(h,0)==c*X.get(h,0) for h in X.keys()|Y.keys())
          S={h:-v/c for h,v in R.items()};M={h:fmod(v) for h,v in S.items()}
          Z.append((i,c,S,M))
      for x,y,z in combinations(Z,3):
          count['triples']+=1
          A=[]
          for i in x[3].keys()|y[3].keys()|z[3].keys():
             a0=(x[3].get(i,0)-z[3].get(i,0))%p0;b0=(y[3].get(i,0)-z[3].get(i,0))%p0
             A.append((a0,b0,int(B[i][1])))
          m=modulo_lines(A,p0)
          if m<4:count['modular_rejected']+=1;continue
          count['modular_candidates']+=1
          A=[];keys=[]
          for i in x[2].keys()|y[2].keys()|z[2].keys():
             a0=x[2].get(i,0)-z[2].get(i,0);b0=y[2].get(i,0)-z[2].get(i,0)
             A.append((F(a0),F(b0),B[i][1]));keys.append(i)
          C,R=exact_candidates(A)
          if R:
             unclosed.append(dict(donors=[w[0] for w in (x,y,z)],identical_lines=[list(map(str,r)) for r in R]))
          for (a0,b0),n in C:
             W=[a0/x[1],b0/y[1],-(a0+b0)/z[1]]
             if any(not c or c.denominator!=1 for c in W):continue
             N={i:a0*u+b0*v for i,(u,v,c) in zip(keys,A)}
             V=[(d,w-N.get(i,0)) for i,(d,w) in enumerate(B)]
             if any(q.denominator!=1 for w,q in V):continue
             V.extend((D[t[0]],v) for t,v in zip((x,y,z),W))
             V=[(tuple(map(F,a)),tuple(map(F,b)),tuple(q*F(c) for c in d)) for (a,b,d),q in V if q]
             assert len(V)<=313
             f=a.output.with_name(a.output.stem+'-EXACT-integer-scheme.json');render(sh,V,f);win=str(f);break
          if win:break
      if win:break
  with a.output.open('x') as q:json.dump(dict(format=sh,input_rank=len(T),donors=len(D),classes_size_atleast3=Counter(map(len,K)),
      counts=count,complete=complete,remaining_coincident_line_families=unclosed,explicit_integer_win=win,
      scope='Only same rational quotient-line classes of three donors. Integer weights imply points in the modular affine-line arrangement. Coincident exact cancellation lines, if any, are reported as unresolved.'),q,indent=2);q.write('\n')
  print(dict(counts=count,complete=complete,remaining=len(unclosed),win=win),flush=True)
if __name__=='__main__':main()
