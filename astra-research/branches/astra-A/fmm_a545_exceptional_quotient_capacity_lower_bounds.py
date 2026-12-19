"""Finite active-product capacity bounds for the seven exceptional 6×6×6 quotient tensors."""
from pathlib import Path
from itertools import product,combinations,permutations
import argparse,json,collections,time
import z3
from fmm_a542_exceptional_three_output_quotient_rank11_flags import cube,K
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import rank,ix,koszul
from fmm_a495_native_escape_depth_two_three_independent import eliminate,normal

def xor(xs):
 c=0
 for x in xs:c^=x
 return c

def mm(A,B):return [xor(A[j]for j in ix(x))for x in B]
def inv(A):
 Q={xor(A[j]for j in ix(x)):x for x in range(8)};return [Q[1<<i]for i in range(3)]

def poly(a,b):return xor(a<<j for j in ix(b))
def mod(a,b):
 while a and a.bit_length()>=b.bit_length():a^=b<<(a.bit_length()-b.bit_length());
 return a

def detpoly(A,B):
 r=0
 for P in permutations(range(3)):
  x=1
  for i,j in enumerate(P):x=poly(x,((A[i]>>j)&1)|(((B[i]>>j)&1)<<1))
  r^=x
 return r

def flag(d,k):
 for I in combinations(range(d),k):
  F=[(i,j)for i,p in enumerate(I)for j in range(p)if j not in I];
  for M in range(1<<len(F)):
   Z=[1<<i for i in I];
   for e in ix(M):i,j=F[e];Z[i]^=1<<j
   yield tuple(Z)

def flatten(T,D):
 R=[]
 for r in range(3):
  i,j=(r+1)%3,(r+2)%3;A=[0]*D[r];
  for z in T:
   t=sum(z[i]<<(D[i]*b)for b in ix(z[j]));
   for o in ix(z[r]):A[o]^=t
  R.append(rank(A))
 return max(R)

def project(T,mode,H):return [tuple(x if k!=mode else sum(((x&v).bit_count()%2)<<j for j,v in enumerate(H)) for k,x in enumerate(z))for z in T]

def bound(T0,D,mode,H,level,B0=None):
 T=project(T0,mode,H);Q=D.copy();Q[mode]=len(H);r=flatten(T,Q);n=len(H)
 if B0 is not None:
  U=[B0[x]for x in H];
  if n==2:
   p=detpoly(*U);
   if p and any(not mod(p,q)for q in (7,11,13)):r=max(r,8)
  elif n in (3,4,5):
   A=[B0[xor(H[i]for i in ix(x))]for x in range(1,1<<n)];
   for C in (x for x in A if rank(x)==3):
    Ci=inv(C);Z=[mm(y,Ci)for y in U]
    for X,Y in combinations(Z,2):r=max(r,6+rank([a^b for a,b in zip(mm(X,Y),mm(Y,X))]))
    if r>=9:break
 if n==5:r=max(r,(K(T,Q,mode)+5)//6)
 if level>=2 and n==3:
  s0=(mode+1)%3;s1=(mode+2)%3;U,V,W=zip(*T);Z=[U,V,W];r=max(r,(koszul(Z[s0],Z[mode],Z[s1],Q[s0],Q[mode],Q[s1],1)+1)//2)
 return r

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=5);p.add_argument('--all-modes',action='store_true');p.add_argument('--level',type=int,default=1);a=p.parse_args();d=a.source.read_text().splitlines();R=[]
 for l in d:
  if not l.startswith('ORBIT '):continue
  e0,e1,e2,n=map(int,l.split()[1:]);T=cube([e0,e1,e2]);D=[6]*3;E=[row for row in T if row[0].bit_length()%2 and row[2].bit_length()%2];
  B0={x:[xor((1<<(w.bit_length()-1)//2)for u,v,w in E if (u.bit_length()-1)//2==i and (v&x).bit_count()%2)for i in range(3)]for x in range(64)};
  C=[]
  for mode in ([1,0,2]if a.all_modes else [1]):
   z=z3.Solver();z.set(timeout=1000*a.seconds);ys=[z3.Int('X'+str(v))for v in range(1,64)];z.add(*(x>=0 for x in ys));z.add(z3.Sum(*ys)==10);F=collections.Counter();
   for d0 in (1,2,3,4,5):
    for H in flag(6,d0):
     r=bound(T,D,mode,H,a.level,B0 if mode==1 else None);F[d0,r]+=1;z.add(z3.Sum(*[ys[v-1]for v in range(1,64)if any((v&w).bit_count()%2 for w in H)])>=r)
   res=z.check();m=None
   if res==z3.sat:
    Z=z.model();m=[(j+1,Z.eval(v).as_long())for j,v in enumerate(ys)if Z.eval(v).as_long()];
   q=dict(mode=mode,result=str(res),profile=[[*k,z]for k,z in sorted(F.items())],capacity_example=m);C.append(q);print([e0,e1,e2],mode,res,'output',m,flush=True)
   if res==z3.unsat:break
  R.append(dict(E=[e0,e1,e2],orbit=n,proven_rank11=any(x['result']=='unsat'for x in C),modes=C))
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),records=R,scope='Integer nonnegative multiplicities of possible nonzero factors over F2, itemized capacity for every dual subspace. Bounds via true modal ranks, anisotropy of regular pencils (an eigenvalue outside F2 and nullity≥2 forces at least 8 products), Strassen commutators, and specified Koszul ranks. UNSAT certifies ≥11; SAT is only a capacity example, not a decomposition.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
