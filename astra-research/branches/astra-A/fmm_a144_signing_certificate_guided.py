"""CEGAR-guided binary rank-313 signing: reuse term-local parity certificates across flips."""
from fmm_a142_binary_neighborhood_sign import *
from dataclasses import dataclass

class Cert:
 def __init__(self,indices,sh):
    M,N,P0=sh;D=[M*N,N*P0,P0*M]
    self.indices=tuple(sorted(indices));self.rows=[];self.delta=0;self.cache={}
    for e in self.indices:
       a,b=divmod(e,D[1]*D[2]);b,c=divmod(b,D[2])
       self.rows.append((1<<a,1<<b,1<<c))
       self.delta+=int(a%N==b//P0 and b%P0==c//M and c%M==a//N)
 def term(self,t):
    v=self.cache.get(t)
    if v is not None:return v
    x,y,z=t;F0=F1=F2=0;c=0
    for a,b,w in self.rows:
       if x&a and y&b and z&w:
          F0^=a;F1^=b;F2^=w;c+=1
    v=bool(F0|F1|F2),c%4;self.cache[t]=v
    return v
 def status(self,T):
    b=0;s=0
    for t in T:
       w,c=self.term(t);b+=w;s+=c
    return b,(s-self.delta)%4
 def excludes(self,T):
    b,w=self.status(T)
    return b==0 and w==2

def make_cert(n,trace,rows,sh):
    L=[rows[i][0] for i in trace]
    return Cert(L,sh)

def goto(T,g):
    W=tuple(T);P=[defaultdict(list) for _ in range(3)]
    for i,t in enumerate(W):
       for k,x in enumerate(t):P[k][x].append(i)
    bag=[]
    for k,H in enumerate(P):
       for v in H.values():
           for a,b in combinations(v,2):bag.extend([(k,a,b),(k,b,a)])
    if not bag:return None
    k,r,s=g.choice(bag);i,j=(k+1)%3,(k+2)%3
    Z=list(T);u=list(T[r]);v=list(T[s]);u[i]^=v[i];v[j]^=u[j];Z[r]=tuple(u);Z[s]=tuple(v)
    return norm(Z)
def plus(T,g):
    r,s=g.sample(range(len(T)),2);k=g.randrange(3)
    v=list(T[r]);v[k]=T[s][k];u=list(T[r]);u[k]^=v[k]
    Z=list(T);Z[r]=tuple(u);Z.append(tuple(v))
    return norm(Z)
def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('output',type=Path)
  p.add_argument('--seconds',type=int,default=80);p.add_argument('--seed',type=int,default=321977)
  a=p.parse_args()
  sh,T=data(a.input);D=[sh[k]*sh[(k+1)%3] for k in range(3)]
  U=norm(bits(T));n=len(U);var,W,G=encode(as_f(U,D),sh);R,C,V=elim(W,[])
  assert C;cert=make_cert(n,C,W,sh);assert cert.excludes(U)
  collection=[cert];visited={U};rng=Random(a.seed)
  P=[U];S=U;hist=[];found=None;t=time.monotonic();counts=Counter();updates=[]
  for d in range(90000):
     if time.monotonic()-t>=a.seconds:break
     counts['steps']+=1
     if d%137==0 or len(S)>n+2:
         S=rng.choice(P);counts['resets']+=1
     C0=[]
     if d%13==0 and len(S)<n+2:C0.append(plus(S,rng))
     for _ in range(3):
         W=goto(S,rng)
         if W is not None:C0.append(W)
     if not C0:continue
     Y=[]
     for W in C0:
         c=sum(X.excludes(W) for X in collection) if len(W)<=n else 0
         Y.append((len(W)>n,c,W in visited,rng.random(),W))
     # Occasionally keep an excursion above rank to permit a fresh reduction.
     S=rng.choice(C0) if len(S)>n or rng.randrange(6)==0 else min(Y)[-1]
     if len(S)>n:continue
     if S in visited:continue
     visited.add(S);counts['visited_rank_313_or_below']+=1
     if len(S)<n:
         from fmm_a03_targeted_flips import render
         f=a.output.with_name(out0+'-MOD2-scheme.json') if (out0:=a.output.stem) else a.output.with_suffix('.mod2.json')
         render(sh,as_f(S,D),f);hist.append(dict(binary_drop=len(S),file=str(f)));found=str(f);break
     if len(P)<80:P.append(S)
     elif rng.randrange(9)==0:P[rng.randrange(len(P))]=S
     if any(X.excludes(S) for X in collection):
         counts['skipped_reusing_cert']+=1;continue
     counts['full_parity_solves']+=1
     F0=as_f(S,D);var,W,G=encode(F0,sh);R,C,V=elim(W,[])
     if C:
         new=make_cert(n,C,W,sh);assert new.excludes(S)
         if new.indices not in [q.indices for q in collection]:
            collection.append(new);updates.append([d,len(new.indices)])
         if len(collection)>20:collection=collection[:2]+collection[-18:]
         if counts['full_parity_solves']%10==0:print('step',d,'counts',counts,'certs',len(collection),flush=True)
     else:
         print('parity feasible',d,flush=True)
         st,q=exact_or_sat(W,R,var,16);hist.append(dict(step=d,check=st))
         if q is not None:
             A=[[list(0 for x in v) for v in w] for w in F0]
             for j,(r,k,i) in enumerate(var,1):A[r][k][i]=-1 if (q>>j)&1 else 1
             from fmm_a03_targeted_flips import render
             f=a.output.with_name(a.output.stem+'-EXACT-scheme.json');render(sh,A,f);found=str(f);break
  with a.output.open('x') as q:json.dump(dict(format=sh,input_rank=n,stats=counts,certificate_updates=updates,
       final_certificates=[list(z.indices) for z in collection],candidates=hist,scheme=found,
       scope='Guided finite search; a reused dual certificate is exact on each skipped signed support, no enumeration of the whole graph.'),q,indent=2);q.write('\n')
  print(counts,'certificate updates',len(updates),'scheme',found,flush=True)
if __name__=='__main__':main()
