"""Matrix multiplication Koszul lower bounds on exactly pinned rectangular residuals over F2."""
from pathlib import Path
import itertools,math,json,random
from binary425_D109_single_axis_tangent import D,bits,calc,target
from binary425_D114_pair_span_exact_hyperplanes import cols_with_reps,rep,canon_basis
from binary425_D110_mixed_slot_screen import insert
def action(T,P,Q,R):
 M=[[P[i]*2+Q[j]for i in range(4)for j in range(2)],
         [Q[j]*5+R[k]for j in range(2)for k in range(5)],
         [R[k]*4+P[i]for k in range(5)for i in range(4)]]
 return tuple(sum(1<<p[j]for j in bits(z)) for p,z in zip(M,T))
def compress(T):
 B=[list(canon_basis(u[a]for u in T).values())for a in range(3)]
 C=[cols_with_reps(x)for x in B]
 return tuple(map(len,B)),[tuple(rep(C[a],t[a])for a in range(3))for t in T]
def tensor(T):
 Z=set()
 for t in T:Z.symmetric_difference_update(itertools.product(*(bits(v)for v in t)))
 return tuple(sorted(Z))
def project(Z,h,d,s,seed):
 Q=random.Random(seed)
 B=[1<<i for i in range(s)]
 if seed==0:B.extend([0]*(d-s))
 else:B.extend(Q.randrange(1<<s)for i in range(d-s));Q.shuffle(B)
 R=set()
 for e in Z:
    K=list(e)
    for i in bits(B[e[h]]):
      K[h]=i;t=tuple(K)
      if t in R:R.remove(t)
      else:R.add(t)
 return tuple(sorted(R))
def koss(Z,D,h,b,c,p):
 a=D[h];n=D[b];m=D[c]
 L=[sum(1<<j for j in z)for z in itertools.combinations(range(a),p)]
 M=[sum(1<<j for j in z)for z in itertools.combinations(range(a),p+1)]
 idx={v:i for i,v in enumerate(M)}
 W=[[[]for i in range(n)]for j in range(a)]
 J=[]
 for i in range(a):
  J.append([(j,idx[v|(1<<i)])for j,v in enumerate(L)if not(v>>i&1)])
 C=[0]*(n*len(L))
 for e in Z:
  i,j,z=[e[q]for q in (h,b,c)]
  for f,g in J[i]:C[j*len(L)+f]^=1<<(z*len(M)+g)
 Q={}
 for z in C:insert(Q,z)
 r=len(Q);q=math.comb(a-1,p)
 return r,q,(r+q-1)//q
def audit(T,lower,cap=10,seeds=3):
 dim,T=compress(T);Z=tensor(T);out=[];best=max(dim)
 for h in range(3):
  b,c=[i for i in range(3)if i!=h]
  for d in range(3,min(cap,dim[h])+1):
   for j in range(seeds if d!=dim[h] else 1):
    P=Z if d==dim[h]else project(Z,h,dim[h],d,j)
    A=list(dim);A[h]=d
    for p in range(1,d-1):
     if min(A[b]*math.comb(d,p),A[c]*math.comb(d,p+1))<lower*math.comb(d-1,p)+1:continue
     r,q,k=koss(P,A,h,b,c,p);out.append((h,d,j,p,r,q,k))
     if k>best:best=k
     if k>lower:return dim,k,out
 return dim,best,out
def main():
 P=Path('binary425-D126-involution-scout-results.json');J=json.loads(P.read_bytes())['max_pins_by_type']['4-2-4']
 T=[tuple(t)for t in J['terms']];F=[tuple(t)for t in J['pairs']]
 out=[]
 p=len(F)
 for keep in (p,p-1,p-2):
  for ids in itertools.islice(itertools.combinations(range(p),keep), 4 if keep<p else 1):
   pins=[L for i in ids for L in(F[i],action(F[i],J['row'],J['inner'],J['column']))]
   assert len(set(pins))==2*len(ids)
   Q=[t for t in T if t not in pins]
   assert calc(Q)==target^calc(pins)
   a,k,R=audit(Q,len(Q)-1)
   print(ids,'remaining',len(Q),'dims',a,'lower',k,'checks',len(R),flush=True)
   out.append({'pinned_ids':ids,'old_rank':len(Q),'dims':a,'lower':k,'checks':R})
   Path('binary425-D130-pinned-koszul-results.json').write_text(json.dumps({'shape':[4,2,5],'results':out},indent=2)+'\n')
if __name__=='__main__':main()
