"""One exact projective flip followed by a merge, globally across the witness."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from pathlib import Path
from time import perf_counter
from math import lcm
import gzip,sys,json
from merge_weighted_pairs_exact import load,read,normalize
p=Path(__file__).resolve().parent
def run(path,maxfind):
 t0=perf_counter()
 with gzip.open(path,'rt') as f:
    S,n=load(f);T=[(w,tuple(tuple(q) for q in V)) for w,V in map(read,f)]
 assert len(T)==n;G=[defaultdict(list) for _ in range(3)];Sp={}
 for i,(w,V) in enumerate(T):
    for k,W in enumerate(V):
        G[k][W].append(i);Sp.setdefault(W,(dict(W),set(i for i,c in W)))
 for k,R in enumerate(G):print('axis',k,'nonunique terms',sum(len(v) for v in R.values() if len(v)>1),'maxgroup',max(map(len,R.values())),flush=True)
 def dependencies(A,B,C):
    if C==A or C==B or A==B:return None
    AA,AS=Sp[A];BB,BS=Sp[B];CC,CS=Sp[C]
    if not CS<=AS|BS or not AS<=BS|CS or not BS<=AS|CS:return None
    i=A[0][0];a=A[0][1];b=BB.get(i,0);c=CC.get(i,0)
    for j in AS|BS:
        a0=AA.get(j,0);b0=BB.get(j,0);D=a*b0-a0*b
        if D:
            u=c*b0-CC.get(j,0)*b;v=a*CC.get(j,0)-a0*c;break
    else:return None
    if not u or not v:return None
    if any(u*AA.get(i,0)+v*BB.get(i,0)!=D*CC.get(i,0) for i in AS|BS):return None
    return F(u,D),F(v,D)
 out=[];attempts=Counter();seen=set()
 for j in range(3):
    for k,l in (((j+1)%3,(j+2)%3),((j+2)%3,(j+1)%3)):
      for Q in G[j].values():
        if len(Q)<2:continue
        for i in Q:
          w,A=T[i];J=G[l][A[l]]
          if len(J)<2:continue
          for h in Q:
            if i==h:continue
            u,B=T[h]
            for t in J:
              if t in (i,h):continue
              P=tuple(sorted((i,h,t)))
              if P in seen:continue
              attempts[j,k]+=1
              v,C=T[t];rr=dependencies(A[k],B[k],C[k])
              if not rr:continue
              a,b=rr;L=defaultdict(F,{i:w/a*c for i,c in A[j]})
              for i0,c in C[j]:L[i0]+=v*c
              K=defaultdict(F,{i:u*c for i,c in B[l]})
              for i0,c in A[l]:K[i0]-=w*b/a*c
              w0,A0=normalize({i:c for i,c in L.items() if c});w1,A1=normalize({i:c for i,c in K.items() if c})
              R=list(A);R[j]=tuple(A0);R[k]=C[k];Z=list(B);Z[l]=tuple(A1)
              # Check the two replacement terms against all coefficients of the three source terms.
              D=defaultdict(F)
              for q,S0 in ((w,A),(u,B),(v,C),(-w0,R),(-w1,Z)):
                if not q:continue
                for (i0,a0),(j0,b0),(k0,c0) in __import__('itertools').product(*S0):D[i0,j0,k0]+=q*a0*b0*c0
              assert not any(D.values()),(i,h,t,j,k,l)
              seen.add(P);out.append(dict(drops=[i,h,t],shared=j,fitted=k,preserved=l,coeffs=[str(a),str(b)],updates=[[str(w0),R],[str(w1),Z]],exact_coeffs=len(D)));print('FOUND',out[-1]['drops'],j,k,'elapsed',round(perf_counter()-t0,1),flush=True)
              if len(out)>=maxfind:break
            if len(out)>=maxfind:break
          if len(out)>=maxfind:break
        if len(out)>=maxfind:break
      if len(out)>=maxfind:break
    if len(out)>=maxfind:break
 (p/(Path(path).name.removesuffix('.txt.gz')+'-E40-hinges.json')).write_text(json.dumps(dict(shape=S,n=n,attempts=[(k,v) for k,v in sorted(attempts.items())],findings=out,secs=perf_counter()-t0),indent=2)+'\n')
 print('found',len(out),'attempts',sum(attempts.values()),'sec',round(perf_counter()-t0,2),flush=True)
if __name__=='__main__':run(Path(sys.argv[1]),int(sys.argv[2]))
