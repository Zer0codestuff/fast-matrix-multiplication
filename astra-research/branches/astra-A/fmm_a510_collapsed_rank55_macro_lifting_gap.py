"""A low-rank collapsed core cast as a finite commuting-projector lifting problem."""
from pathlib import Path
from itertools import product,combinations
import argparse,json,re,ast,random,collections,math
from fractions import Fraction
from fmm_a507_integer_macro_linear_lift_independent import expand
from fmm_a498_exact_offdiagonal_grade_lifts import word,ix
from fmm_a495_native_escape_depth_two_three_independent import eliminate,normal,rank

def xor(xs):
 r=0
 for x in xs:r^=x
 return r

def read_mpl(fp):
 s=fp.read_text();line=next(x for x in s.splitlines()if x.startswith('Tensor:='));P=[]
 for x in re.findall(r'Matrix\(\d+,\s*\d+,\s*(\[\[.*?\]\])\s*\)',line):P.append([[Fraction(v)for v in z]for z in ast.literal_eval(re.sub(r"(?<![A-Za-z0-9_])(-?\d+\s*/\s*\d+)",lambda m:repr(m.group(1).replace(" ","")),x))]);
 assert len(P)==165
 T=[]
 for a,b,c in zip(P[::3],P[1::3],P[2::3]):
  u=[b[i][s]for i,s in product(range(3),range(8))];w=[c[s][i]for i,s in product(range(3),range(8))];v=[a[j][i]for i,j in product(range(3),range(3))];T.append((u,v,w))
 E={(8*i+s,3*i+j,8*j+s):1 for i,j,s in product(range(3),range(3),range(8))};assert expand(T)==E
 return T

def read_json(fp):
 d=json.loads(fp.read_bytes());T=[]
 for a,b,c in zip(*(d[x]for x in 'uvw')):
  u=b;w=[c[3*s+i]for i,s in product(range(3),range(8))];v=[a[3*j+i]for i,j in product(range(3),range(3))];T.append((u,v,w))
 assert expand(T)=={(8*i+s,3*i+j,8*j+s):1 for i,j,s in product(range(3),range(3),range(8))}
 return T

def pairs(S):
 if not S:yield ();return
 a,*R=S
 for j,b in enumerate(R):
  mask=(1<<a)|(1<<b)
  for Q in pairs(R[:j]+R[j+1:]):yield (mask,*Q)

def matid(D):return sum(1<<(8*i+i)for i in ix(D))
def mulcols(A,x):return xor(A[i]for i in ix(x))
def inv(A):
 m={mulcols(A,x):x for x in range(256)};return [m[1<<x]for x in range(8)]
def frame(rr):
 X=[]
 while len(X)<8:
  a=rr.randrange(1,256)
  if rank(X+[a])>len(X):X.append(a)
 return X

def pack(A):return sum(x<<(8*i)for i,x in enumerate(A))

def primitive(X):
 C=math.lcm(*(Fraction(x).denominator for x in X));Z=[int(x*C)for x in X];d=math.gcd(*Z);assert d;return [x//d for x in Z]

def sat2(T):
 A=[[w0*u0 for w0 in primitive(w)for u0 in primitive(u)]for u,v,w in T];steps=0
 while True:
  W={};rel=None;X=[sum((z&1)<<j for j,z in enumerate(a))for a in A];
  for i,q in enumerate(X):
   c=1<<i
   while q:
    j=q.bit_length()-1
    if j not in W:W[j]=(q,c);break
    z,b=W[j];q^=z;c^=b
   if not q:rel=c;j0=i;break
  if rel is None:return X,steps,max(abs(z)for a in A for z in a)
  assert steps<300 and rel;Y=[j for j in ix(rel)if j!=j0];
  C=[a-sum(A[j][k]for j in Y)for k,a in enumerate(A[j0])];assert not any(x%2 for x in C)and any(C);A[j0]=[x//2 for x in C];steps+=1

def examine(T,max0,rseed):
 rr=random.Random(rseed);D,steps,maxcoeff=sat2(T);B=eliminate(D);r0=len(B);H=[];
 for t,s in product(range(8),repeat=2):H.append([normal(1<<((8*j+t)*24+(8*i+s)),B)for i,j in product(range(3),repeat=2)]);
 II=matid(255);
 def F(P):return [xor(H[i][j]for i in ix(P))for j in range(9)]
 assert not any(F(II));rel=[];Z={};
 for i,h in enumerate(H):
  x=sum(v<<(576*j)for j,v in enumerate(h));c=1<<i
  while x:
   m=x.bit_length()-1
   if m not in Z:Z[m]=(x,c);break
   y,b=Z[m];x^=y;c^=b
  if not x:rel.append(c)
 A=[];best=-1;winner=None;hist=collections.Counter();
 def tally(p,q,descr):
  nonlocal best,winner
  r=rank(F(p)+F(q));j0=27-r;hist[descr['kind'],j0]+=1
  if j0>best:best=j0;winner=dict(meta=descr,projectors=[p,q],target_pair_intersection=best,needed_additions=r)
 for P in pairs(list(range(8))):
  tally(matid(P[0]|P[3]),matid(P[1]|P[3]),dict(kind='coordinate-pairs',pairs=P));
 for i in range(max0):
  A0=frame(rr);A1=inv(A0);P=pack([mulcols(A0,x&195)for x in A1]);Q=pack([mulcols(A0,x&204)for x in A1]);tally(P,Q,dict(kind='mixed-inner-frame',frame=A0));
 R=dict(rank_terms=len(T),dyad_pair_rank=r0,two_saturating_steps=steps,saturated_max_abs_coefficient=maxcoeff,full_copy_inner_kernel_dim=len(rel),full_copy_inner_kernel=[hex(z)for z in rel],best=winner,target_budget=59-r0,hist=[[*k,z]for k,z in sorted(hist.items())]);
 return R

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--trials',type=int,default=2000);p.add_argument('--alt',type=Path,action='append',default=[]);a=p.parse_args();P=[a.source]+a.alt;R=[]
 for i,f in enumerate(P):
  T=read_mpl(f)if f.suffix=='.mpl'else read_json(f);r=examine(T,a.trials,510+i);r.update(source=str(f));R.append(r);print(f.name,len(T),r['full_copy_inner_kernel_dim'],r['best'],r['target_budget'],flush=True)
 with a.out.open('x')as f:json.dump(dict(schemes=R,scope='Read-only exact verification of primary rank55 Lille collapsed scheme and optional local references, then saturated two-local WU quotient census: raw rational dyads are replaced by an integral basis whose binary reduction has full rank, by exact index-halving on binary dependencies. D4 macro after sign-straightening contains M3⊗I8 and two further independent colors given by commuting rank-four projectors with joint eigenspaces of dimension two. Candidate GL8 frames are exact; finite pilots are not global nonexistence. To lift a rank r collapsed dyad basis to ≤59, residual rank of both colors in its WU quotient must be ≤59−r.'),f,indent=2);f.write('\n')
if __name__=='__main__':main()
