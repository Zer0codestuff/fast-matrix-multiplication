"""Enumerate exact binary length-9 output weight capacities and impose simultaneous rank-tight supports."""
from pathlib import Path
from itertools import product,combinations_with_replacement
from collections import defaultdict,Counter
import argparse,json,time
from fmm_a557_four_plane_row_retractions import cube
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import rank,ix
from fmm_a495_native_escape_depth_two_three_independent import eliminate,normal

def xor(xs):
 x=0
 for a in xs:x^=a
 return x

def conv(Q):
 return xor(sum(1<<(30*i+6*j+k)for i,j,k in product(*map(ix,z)))for z in Q)
def build(T):
 B=[None]
 for f in range(1,32):
  W=[0]*6
  for u,v,w in T:
   if (v&f).bit_count()%2:
    for j in ix(u):W[j]^=w
  U=[sum(((x>>j)&1)<<i for i,x in enumerate(W))for j in range(6)];r=rank(U);assert r==rank(W)and r%2==0
  B.append((r,eliminate(U),eliminate(W)))
 return B
def add(a,b):return (a^b)^(((a&b)&0x5555555555555555)<<1)
def neg(a):return a^((a&0x5555555555555555)<<1)
P=[[(v&f).bit_count()%2 for f in range(32)]for v in range(32)]
SIG=[sum(P[v][f]<<(2*(v-1))for v in range(1,32))for f in range(32)]
def sig(F):
 s=0
 for f in F:s=add(s,SIG[f])
 return s

def enumerate_codes(B,cap=6):
 r=[0]+[z[0]for z in B[1:]]
 slack=144-sum(r);q=Counter();witness=[];h=[]
 if slack<0:return {'parity':[],'slack':slack,'counts':{},'witnesses':[]}
 for parity in ([0] if slack<16 else range(32)):
  basic=[r[i]+P[parity][i]for i in range(32)];g=(144-sum(basic))//2
  if g>cap:
   q['unopened_large_even_slack']+=1;h.append([parity,g,False]);continue
  t=[sum(basic[f]for f in range(32)if P[v][f])for v in range(1,32)]
  assert all(x%2==0 for x in t)
  want=sum(((-x//2)%4)<<(2*i)for i,x in enumerate(t))
  a=defaultdict(list);k=g//2
  for x in combinations_with_replacement(range(1,32),k):a[sig(x)].append(x)
  qq=Counter()
  for y in combinations_with_replacement(range(1,32),g-k):
   for x in a.get(add(want,neg(sig(y))),[]):
    if x and y and x[-1]>y[0]:continue
    for v in range(1,32):assert (t[v-1]+2*sum(P[v][f]for f in x+y))%8==0
    m=[(v,(t[v-1]+2*sum(P[v][f]for f in x+y))//8-9)for v in range(1,32)]
    qq['integral_caps']+=1
    if any(n<0 for v,n in m):continue
    m=[(v,n)for v,n in m if n];assert sum(n for v,n in m)==9
    weights=[sum(n*P[v][f]for v,n in m)for f in range(32)]
    assert all(weights[f]==basic[f]+2*(x+y).count(f)for f in range(32))
    qq['nonnegative_caps']+=1
    tight=[f for f in range(1,32)if weights[f]==r[f]]
    J=[];ok=True
    for v,n in m:
     Y=[f for f in tight if P[v][f]]
     U=[u for u in range(1,64)if all(not normal(u,B[f][1])for f in Y)]
     W=[w for w in range(1,64)if all(not normal(w,B[f][2])for f in Y)]
     if not U or not W or n>min(rank(U),rank(W)):
      # If Y were empty, the last dimension test would be invalid in general; but 9 with
      # repeated v then use a contraction with exactly rank many individual added terms.
      if not Y and U and W:pass
      else:ok=False;break
     J.append([v,n,U,W])
    if not ok:continue
    qq['each_label_fits']+=1
    for f in tight:
     A=[z for z in J if P[z[0]][f]]
     # Check all nonempty label subsets: the original active U and W factors are independent.
     for z in range(1,1<<len(A)):
      G=[A[i]for i in ix(z)];dim=sum(n for v,n,u,w in G)
      if min(rank([p for v,n,u,w in G for p in u]),rank([p for v,n,u,w in G for p in w]))<dim:ok=False;break
     if not ok:break
    if not ok:continue
    qq['all_tight_hall']+=1
    witness.append(dict(m=m,slack_f=x+y,parity=parity,local_product_masks=J))
  h.append([parity,g,True,dict(qq)]);q.update(qq)
 return {'parity':h,'slack':slack,'counts':dict(q),'witnesses':witness}

def main():
 P0=argparse.ArgumentParser();P0.add_argument('source',type=Path);P0.add_argument('out',type=Path);P0.add_argument('--cap',type=int,default=6);P0.add_argument('--ids',type=int,nargs='*');a=P0.parse_args()
 R=[]
 V=json.loads(a.source.read_text())['records']
 for e in V:
  if e['done'] or (a.ids and e['id'] not in a.ids):continue
  Q,cv=cube(e['E']);B=build(Q);Y=enumerate_codes(B,a.cap);T=conv(Q);ok=[]
  for w in Y.pop('witnesses'):
   U=[conv([(u,v,z)])for v,n,A,C in w['local_product_masks']for u,z in product(A,C)];H=eliminate(U)
   if not normal(T,H):ok.append(w)
  g=Y['slack'];d=dict(id=e['id'],E=e['E'],orbit=e['orbit'],complete=not Y['counts'].get('unopened_large_even_slack',0),stats=Y,span_survivors=ok);R.append(d)
  print(e['id'],e['E'],g,d['complete'],Y['counts'],len(ok),flush=True)
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),records=R,scope='Dimension-five binary output code of an exact nine-term decomposition. Sum of 31 contraction weights is 16*9. Weight parity linear. Meet-in-middle enumerates slack multisets under exact Walsh integrality. Rank-tight slice factors lie in their slice row and column spaces and are independent. If the combined dictionary cannot span the tensor, output multiplicity profile impossible. Positive profiles are necessary only.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
