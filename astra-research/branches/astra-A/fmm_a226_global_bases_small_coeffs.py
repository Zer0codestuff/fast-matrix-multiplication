"""Exact ambient GL basis search for fewer nonternary coefficients at rank 313."""
from fmm_a209_local_hensel_2adic import *
import heapq,time

def penalty(a):
 b=np.abs(a);return np.count_nonzero(b)+30*np.count_nonzero(b>1)+20000*np.square(np.maximum(b-2,0)).sum()
def cost(T):return sum(int(penalty(w)) for w in T)
def objective(T):return (max(int(np.abs(w).max()) for w in T),sum(int(np.count_nonzero(np.abs(w)>1)) for w in T),sum(int(np.count_nonzero(w)) for w in T))
def data0(inp):
 X=json.loads(inp.read_bytes());n=X['n'];m=X['m'];T=[np.array(X[k],dtype=np.int16).reshape((m,n[i],n[(i+1)%3])) for i,k in enumerate(('u','v','w'))];return n,T

def candidates(T,matrices):
 out=[]
 for k in range(3):
   j=(k+2)%3;A=T[k];B=T[j];n=A.shape[1]
   p=[int(penalty(A[:,r,:]))+int(penalty(B[:,:,r])) for r in range(n)]
   for r in range(n):
     for s in range(r+1,n):
        x,y=A[:,r,:],A[:,s,:];z,w=B[:,:,r],B[:,:,s];p0=p[r]+p[s]
        for a,b,c,d,e in matrices:
           # P=[a b;c d] on the two row-fibers, P^{-1}=det(P)*[d -b;-c a] on the dual columns.
           X=a*x+b*y;Y=c*x+d*y;Z=e*(d*z-c*w);W=e*(-b*z+a*w)
           p1=int(penalty(X))+int(penalty(Y))+int(penalty(Z))+int(penalty(W));out.append((p1-p0,(k,r,s,a,b,c,d,e)))
 return out

def apply(T,meta):
 k,r,s,a,b,c,d,e=meta;j=(k+2)%3;R=list(T);A=T[k];B=T[j];C=A.copy();D=B.copy();x,y=A[:,r,:],A[:,s,:];z,w=B[:,:,r],B[:,:,s];C[:,r,:]=a*x+b*y;C[:,s,:]=c*x+d*y;D[:,:,r]=e*(d*z-c*w);D[:,:,s]=e*(-b*z+a*w);R[k]=C;R[j]=D;return R

def main():
 p=__import__('argparse').ArgumentParser();p.add_argument('seed',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=25);p.add_argument('--depth',type=int,default=5);p.add_argument('--width',type=int,default=6);a=p.parse_args();start=time.monotonic()
 n,T=data0(a.seed);u=cost(T);best=u;best_v=T;path=[];seed_obj=objective(T)
 X=[];simple=[]
 for r in product(range(-2,3),repeat=4):
   a0,b,c,d=r;g=a0*d-b*c
   if abs(g)!=1 or sum(bool(x) for x in r)<=2:continue
   if a0<0 or (a0==0 and b<0):continue # simultaneous sign can be absorbed as a free signed permutation
   X.append((*r,g))
   if (a0,d)==(1,1) and (b==0)^(c==0):simple.append((*r,g))
 H=[(T,[],u)];seen={b''.join(v.tobytes() for v in T)};J=[]
 for k in range(a.depth):
   P=[];N=0
   for V,W,m in H:
     if time.monotonic()-start>a.seconds:break
     C=candidates(V,X if k==0 else simple);N+=len(C)
     for dc,x in heapq.nsmallest(a.width*2,C):
       U=apply(V,x);m0=m+dc;z=b''.join(v.tobytes() for v in U)
       if z in seen:continue
       seen.add(z);q=[*W,x];P.append((U,q,m0))
       if m0<best:best=m0;best_v=U;path=q;print('best',objective(U),'depth',len(path),flush=True)
   J.append(dict(depth=k+1,node_count=len(H),candidate_steps=N,best_score=best,exact_objective=objective(best_v)))
   if not P or time.monotonic()-start>a.seconds:break
   H=sorted(P,key=lambda u:u[2])[:a.width]
 win=None
 if best<u:
   m=len(T[0]);A=[w.reshape(m,-1).astype(np.int64) for w in T];B=[w.reshape(m,-1).astype(np.int64) for w in best_v];assert np.array_equal(ev(A),ev(B))
   f=a.out.with_name(a.out.stem+'-EXACT.json');withopen=dict(n=n,m=m,**{k:B[i].tolist() for i,k in enumerate('uvw')})
   with f.open('x') as q:json.dump(withopen,q,separators=(',',':'));q.write('\n')
   win=str(f)
 with a.out.open('x') as q:json.dump(dict(source=str(a.seed),seed=seed_obj,best=objective(best_v),root_moves=len(X),continuation_moves=len(simple),history=J,path=path,exact_win=win,
    scope='All first GL2(Z) blocks whose entries have absolute value <=2, modulo irrelevant simultaneous diagonal signs. Beam continuation, not a global gauge bound.'),q,indent=2);q.write('\n')
 print(dict(seed=seed_obj,best=objective(best_v),win=win),flush=True)
if __name__=='__main__':main()
