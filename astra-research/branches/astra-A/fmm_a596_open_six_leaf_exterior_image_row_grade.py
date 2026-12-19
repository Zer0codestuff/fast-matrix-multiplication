"""Near-tight rank19 exterior support dictionary for the 23-term open six-flag leaf."""
from pathlib import Path
from itertools import product,combinations
from collections import defaultdict,Counter
import argparse,json
from fmm_a546_recursive_support_loss_for_exceptional_quotients import project
from fmm_a495_native_escape_depth_two_three_independent import eliminate,normal
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import rank,ix,xor
from fmm_a492_verified_mixed_bridge_seed_generator import coeff

def board(T,d):
 # Map B∧¹⊗ W* into B∧²⊗ U using raw binary column and row matrix bitboards.
 du,dv,dw=d;assert dv==4;P={sum(1<<j for j in c):i for i,c in enumerate(combinations(range(4),2))}
 M=[0]*(4*dw)
 for u,v,w in T:
  for k in range(4):
   for j in ix(v&~(1<<k)):
    for s in ix(w):M[k*dw+s]^=u<<(du*P[(1<<k)|(1<<j)])
 R=[sum(((x>>j)&1)<<i for i,x in enumerate(M))for j in range(du*6)]
 I=eliminate(M);J=eliminate(R);assert len(I)==len(J)==14
 return P,I,J

def shape(Z):
 n=0;selector=0
 for i,x in enumerate(Z):
  if x:
   if n and x!=n:return None
   n=x;selector|=1<<i
 return (n,selector)

def pool(d,P,B,axis):
 width=d[axis];h=d[0]*(6 if axis==0 else 0)+d[2]*(4 if axis==2 else 0)
 k=h-len(B);comp=[i for i in range(h)if i not in B]
 def cv(x):
  x=normal(x,B);return sum(((x>>j)&1)<<i for i,j in enumerate(comp));
 D=defaultdict(lambda:defaultdict(set));L={}
 for b in range(1,16):
  if axis==2:
   Z=[x for x in range(1,16)if not (x&b).bit_count()%2];R0=list(eliminate(Z).values());assert len(R0)==3
  C=defaultdict(list)
  for u in range(1<<width):
   if axis==0:
    M=[cv(xor(u<<(width*P[(1<<k0)|(1<<j)])for j in ix(b&~(1<<k0))))for k0 in range(4)]
   else:M=[cv(sum(u<<(width*j)for j in ix(x)))for x in R0]
   q=shape(M)
   if q is not None:C[q[1]].append((u,q[0]))
  L[b]={f:len(s)for f,s in C.items()}
  for f in [0]+sorted(set(C)-{0}):
   R=C[0]+([]if f==0 else C[f])
   for y in product(R,repeat=4):
    u=sum(v<<(width*i)for i,(v,g)in enumerate(y));g=sum(g<<(k*i)for i,(v,g)in enumerate(y))
    if u:D[g][b].add(u)
 return D,L

def main():
 P=argparse.ArgumentParser();P.add_argument('source',type=Path);P.add_argument('out',type=Path);a=P.parse_args();d=json.loads(a.source.read_text())['records'];q=[x for x in d if not x['rank24']][0];r=q['certificate'];T,F=project(q['factors'],q['dims'],r['section_axis'],tuple(r['kernel']));assert F==[3,4,4];J,B,C=board(T,F)
 U,up=pool(F,J,B,0);W,wp=pool(F,J,C,2)
 def desc(A):return dict(grades=len(A),options=sum(len(s)for a in A.values()for s in a.values()),pure={str(k):len(v)for k,v in A[0].items()},counts=Counter(sum(map(len,a.values()))for a in A.values()))
 print(T,F,'U',desc(U),'W',desc(W),flush=True)
 M=[(u<<(3*i),v,w<<(4*i))for i in range(4)for u,v,w in T];E=coeff(M,12,4,16)
 def tex(u,v,w):return sum(u<<(12*(j+4*k))for j,k in product(ix(v),ix(w)))
 target=xor(tex(u,v,w)for u,v,w in M)
 Z=[];counts=Counter()
 def join(A,g):
  out=defaultdict(set)
  for q in set([0,g]):
   for b,X in A[q].items():out[b].update(X)
  return {b:tuple(eliminate(X).values())for b,X in out.items()}
 for ug in U:
  U0=join(U,ug)
  for wg in (W if not ug else [0]):
   # If both extensions were nonzero, the factorization through 57 local wedge coordinates
   # would be injective and surjective on the two sides, making rank 57, not 56.
   W0=join(W,wg)
   K=set(U0)&set(W0)
   if rank([u for b in K for u in U0[b]])<12 or rank([w for b in K for w in W0[b]])<16 or rank(K)<4:continue
   counts['modal_pass']+=1
   # Pure vector basis may have many combinations; actual full-tensor linear-span test.
   X=[tex(u,v,w)for v in K for u,w in product(U0[v],W0[v])]
   R=eliminate(X)
   if normal(target,R):continue
   counts['span_pass']+=1
   Z.append(dict(ug=ug,wg=wg,basis_atoms=len(X),span=len(R),U_basis={k:sorted(v)for k,v in U0.items()},W_basis={k:sorted(v)for k,v in W0.items()}))
 print(counts,len(Z),flush=True)
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),local_leaf=T,dims=F,U=desc(U),W=desc(W),local_profile=[up,wp],counts=counts,profiles=Z,scope='Any 19-term decomposition of the collapsed rank56 exterior leaf can extend both the column and row space by at most one dimension. Every rank-one term contributes 3 to exterior rank; both extensions cannot be nonzero because simultaneous rank57 of the factors through a 57D intermediate would force rank57. Enumerate exact projected factor subspaces on both sides, form all candidates with common extension lines and same 4-bit output. No compatible tensor span would rule out rank19; surviving dictionary is only necessary.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
