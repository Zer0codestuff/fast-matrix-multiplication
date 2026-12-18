"""Audit finite-field donor projective quotient classes against exact Q."""
from fmm_a166_native314_fast_integer_triple import *
def main():
  import argparse
  p=argparse.ArgumentParser()
  p.add_argument('native',type=Path);p.add_argument('output',type=Path);p.add_argument('--donors',type=Path,nargs='+',required=True)
  p.add_argument('--inserted',type=Path,nargs='*',default=[]);a=p.parse_args()
  sh,T=data(a.native);B=[primitive_triple(t) for t in T];L=[w for w,q in B];old=set(L)
  U=set()
  for f in a.donors:
      s,V=srcdata(f);assert s==sh;U.update(primitive_triple(t)[0] for t in V)
  for f in a.inserted:
      Q=json.loads(f.read_bytes())
      for r in Q['results']:
          for t,c,x in r.get('inserted',[]):U.add(tuple(tuple(map(int,v)) for v in t))
  D=sorted(U-old);p0=65521
  E=Elim([rep(v,sh,p0) for v in L],p0)
  V=[E.reduce(rep(x,sh,p0))[0] for x in D];assert all(V)
  H=defaultdict(list)
  for i,v in enumerate(V):H[modc(v,p0)].append(i)
  for C in H.values():assert C
  X=Elim([rep(v,sh) for v in L])
  bad=[];n=0;counts=Counter(len(L0) for L0 in H.values())
  for I in H.values():
     if len(I)<2:continue
     first,*others=I;r,_=X.reduce(rep(D[first],sh));assert r
     J=qc(r)
     for j in others:
        w,_=X.reduce(rep(D[j],sh));n+=1
        if not w or qc(w)!=J:bad.append([first,j])
  assert not bad
  # The exact rank lower comes from the injective 314 native basis tested modulo p.
  with a.output.open('x') as q:json.dump(dict(format=sh,input_rank=len(T),donors=len(D),quotient_classes=len(H),
       classes_histogram=counts,zero_quotient_donors=0,all_modular_groups_exact=not bad,exact_comparisons=n,
       pair_count=sum(len(G)*(len(G)-1)//2 for G in H.values()),false_groups=bad),q,indent=2);q.write('\n')
  print(dict(classes=len(H),hist=counts,comparisons=n,all_exact=True),flush=True)
if __name__=='__main__':main()
