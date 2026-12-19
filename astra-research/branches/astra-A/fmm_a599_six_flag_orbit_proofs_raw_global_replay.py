"""Re-expand all supplied wedge/commutator/support certificates on actual four-copy tensors."""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction
import argparse,collections,math,json
from fmm_a598_six_leaf_raw_global_exterior_replay import bits,xor,span,rem

def mode(T,D,j):
 i,k=[p for p in range(3)if p!=j];X=[0]*(D[i]*D[k])
 for v in T:
  for a,b in product(bits(v[i]),bits(v[k])):X[a*D[k]+b]^=v[j]
 return span(X)
def pr(x,P):return sum(((x>>k)&1)<<i for i,k in enumerate(P))
def project(T,D,k,E):
 B=span(E);P=[j for j in range(D[k])if j not in B];Y=[tuple(pr(rem(B,x),P)if j==k else x for j,x in enumerate(z))for z in T];L=D.copy();L[k]-=len(E);
 V=[sorted(mode(Y,L,j))for j in range(3)];Z=[tuple(pr(x,H)for x,H in zip(z,V))for z in Y];return [z for z in Z if all(z)],[len(H)for H in V]
def macro(T,D,fold=None):
 def embed(x,a,b):
  if fold is not None and a==fold:return x
  if a==1:return x<<(D[a]*b)if b<3 else x|(x<<D[a])|(x<<(2*D[a]))
  return x<<(D[a]*b)
 return [tuple(embed(x,a,b)for a,x in enumerate(t))for t,b in product(T,range(4))],[d*(1 if fold==j else 3 if j==1 else 4)for j,d in enumerate(D)]
def wc(T,D,a,p):
 b,c=(a+1)%3,(a+2)%3;I=[sum(1<<j for j in P)for P in combinations(range(D[a]),p)];J={sum(1<<j for j in P):k for k,P in enumerate(combinations(range(D[a]),p+1))};Z=[0]*(len(I)*D[b])
 for t in T:
  for u,x in enumerate(I):
   for j in bits(t[a]&~x):
    for k in bits(t[b]):Z[u*D[b]+k]^=t[c]<<(D[c]*J[x|(1<<j)])
 return len(span(Z))
def mm(T,D,a,f):
 b,c=(a+1)%3,(a+2)%3;Z=[0]*D[b]
 for t in T:
  if (f&t[a]).bit_count()%2:
   for j in bits(t[b]):Z[j]^=t[c]
 return Z
def comp(A,B):return [xor(A[j]for j in bits(x))for x in B]
def check(T,D,C):
 k=C['method'];Q,F=macro(T,D);assert list(C['shape'])==D
 if k=='flatten':return Fraction(max(len(mode(Q,F,j))for j in range(3)))
 if k=='wedge':
  a=C['axis'];F0=D.copy();H=C['projection'];F0[a]=len(H)
  U=[tuple(sum(((x&i).bit_count()%2)<<j for j,i in enumerate(H))if m==a else x for m,x in enumerate(t))for t in T];Z,F=macro(U,F0,a)
  r=wc(Z,F,a,C['p']);assert r==C['global_wedge_rank'];return Fraction(r,math.comb(F[a]-1,C['p']))
 if k=='commutator':
  a=C['axis'];assert a==1
  # The same literal functional on the three independent colors also acts identically on the fourth.
  f=[t|(t<<D[a])|(t<<(2*D[a]))for t in [C['base'],C['left'],C['right']]];B,X,Y=[mm(Q,F,a,t)for t in f];h=len(B)
  # Independently solve the inverse via lowest-pivot column steps.
  I={};
  for k0,x in enumerate(B):
   m=1<<k0
   for j in sorted(I):
    if x>>j&1:y,s=I[j];x^=y;m^=s
   assert x;I[(x&-x).bit_length()-1]=x,m
  def sol(z):
   c=0
   for j in sorted(I):
    if z>>j&1:d,h=I[j];z^=d;c^=h
   assert not z;return c
  X=list(map(sol,X));Y=list(map(sol,Y));r=len(span(a^b for a,b in zip(comp(X,Y),comp(Y,X))));assert r==4*C['comm_rank'];return h+Fraction(r,2)
 if k=='support_retraction':
  a=C['section_axis'];Z,H=project(T,D,a,C['kernel']);A0,D0=macro(Z,H)
  g=max(len(mode(Q,F,j))-len(mode(A0,D0,j))for j in range(3)if j!=a);assert g==4*Fraction(C['gain']);return g+check(Z,H,C['leaf'])
 raise ValueError(k)
def main():
 P=argparse.ArgumentParser();P.add_argument('source',type=Path);P.add_argument('out',type=Path);a=P.parse_args();d=json.loads(a.source.read_text())['records'];R=[]
 for q in d:
  b=check(q['factors'],q['dims'],q['certificate']);assert b==4*Fraction(q['lower']);R.append([q['id'],str(b),q['weight'],q['certificate']['method']]);print(q['id'],b,flush=True)
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),independently_certified=R,closed=sum(Fraction(q[1])>23 for q in R)),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
