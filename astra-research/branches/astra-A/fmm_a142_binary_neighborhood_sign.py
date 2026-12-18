"""Look for a nearby GF(2) rank-313 support that admits an integral +/-1 signing."""
from fmm_a121_binary_support_signing import *
from random import Random

def bits(T):
    return tuple(sorted(tuple(sum((x.numerator&1)<<j for j,x in enumerate(v)) for v in t) for t in T))
def norm(T):
    U=[t for t in T if all(t)];rw=True
    while rw:
       rw=False
       for k in range(3):
          i,j=(k+1)%3,(k+2)%3;B={}
          for h,t in enumerate(U):
             q=t[i],t[j]
             if q not in B:B[q]=h;continue
             e=B[q];v=list(U[e]);v[k]^=t[k]
             U=[x for id,x in enumerate(U) if id not in (e,h)]
             if v[k]:U.append(tuple(v))
             rw=True;break
          if rw:break
    return tuple(sorted(U))
def mutations(T):
    for k in range(3):
       i,j=(k+1)%3,(k+2)%3;Q=defaultdict(list)
       for r,v in enumerate(T):Q[v[k]].append(r)
       for G in Q.values():
         for a,b in combinations(G,2):
           for r,s in [(a,b),(b,a)]:
              W=list(T);u=list(T[r]);v=list(T[s]);u[i]^=v[i];v[j]^=u[j];W[r]=tuple(u);W[s]=tuple(v)
              yield norm(W)
def as_f(T,D):
    return [tuple(tuple(F((w>>i)&1) for i in range(D[k])) for k,w in enumerate(v)) for v in T]

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('output',type=Path)
  p.add_argument('--seconds',type=int,default=55);p.add_argument('--depth',type=int,default=3);p.add_argument('--width',type=int,default=24)
  a=p.parse_args();sh,T=data(a.input);D=[sh[k]*sh[(k+1)%3] for k in range(3)]
  U=norm(bits(T));assert len(U)==len(T)
  wanted=len(U);seen={U};rng=Random(55019);Q=[U];H=[];found=None;t=time.monotonic()
  for d in range(1,a.depth+1):
     if time.monotonic()-t>=a.seconds:break
     P=set()
     for Z in Q:
         for W in mutations(Z):
            if W not in seen:P.add(W)
     seen|=P;R=[];checked=0;bad=0;feasible=0;cuts=[];rn=[]
     P=sorted(P);rng.shuffle(P)
     for Z in P:
       if time.monotonic()-t>=a.seconds:break
       W=as_f(Z,D)
       if len(Z)<wanted:
          from fmm_a03_targeted_flips import render
          p=a.output.with_name(a.output.stem+'-MOD2-scheme.json');render(sh,W,p)
          print('binary rank drop before signing',len(Z),flush=True)
          rn.append(dict(rank=len(Z),scheme=str(p)))
       V,A,G=encode(W,sh);E,C,R0=elim(A,G)
       checked+=1
       if C:
          bad+=1;size=len(C);cuts.append(size);R.append((size,rng.random(),Z));continue
       feasible+=1
       print('signing parity possible',d,checked,len(Z),flush=True)
       res,F0=exact_or_sat(A,E,V,14)
       if F0 is None:R.append((0,rng.random(),Z));continue
       E=[[list(0 for x in v) for v in z] for z in W]
       for j,(r,k,i) in enumerate(V,1):E[r][k][i]=-1 if (F0>>j)&1 else 1
       from fmm_a03_targeted_flips import render
       f=a.output.with_name(a.output.stem+'-EXACT-scheme.json');render(sh,E,f);found=str(f);break
     row=dict(depth=d,parent_count=len(Q),new_neighbors=len(P),tested=checked,exclusions=bad,parity_feasible=feasible,
              certificate_size_histogram=Counter(cuts),binary_rank_drops=rn)
     H.append(row);print(row,flush=True)
     if found:break
     Q=[z for _,_,z in sorted(R)[:a.width]]
     if not Q:break
  with a.output.open('x') as q:json.dump(dict(format=sh,input_rank=wanted,history=H,scheme=found,
     scope='Bounded flip-neighborhood search in F2 with exact parity filters for fixed-support signing; absence only certified at fully explored levels.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
