"""Binary trace-lane routing, two helper bases and physical relative-key tests."""
from collections import Counter
from itertools import product
from random import Random
from pathlib import Path
import json
from replay_fixed_binary_packing_descent import BinaryField

HERE=Path(__file__).parent

def run():
 L,R,a=9,3,3
 q=1<<L;s=(1<<a)-1;F=BinaryField(L,0b1000010001)
 def trace(x):
  v=0
  for _ in range(L):
   v^=x;x=F.mul(x,x)
  assert v in (0,1)
  return v
 def orbit(z):
  S=set()
  for _ in range(L):S.add(z);z=2*z%(q-1)
  return S
 exps=[z for z in range(0,q-1,s)if z==min(orbit(z))]
 w=len(exps);sizes={e:len(orbit(e)) for e in exps}
 assert any(h<L for h in sizes.values()) and any(h==L for h in sizes.values())
 for e,f in product(exps,repeat=2):
  cnt=sum((2**i*e-2**j*f)%(q-1)==0 for i,j in product(range(L),repeat=2))
  assert cnt==(L*L//sizes[e] if e==f else 0)
  assert cnt%2==int(e==f)
 D={0}
 for e in range(s,q-1,s):
  assert (q-1-e)%s==0
  x=e
  while x:D.add(x);x=(x-1)&e
 A=[[trace(F.pow(x,e))if x else 0 for x in range(q)]for e in exps]
 B=[[trace(F.pow(x,(-e)%(q-1)))if x else 0 for x in range(q)]for e in exps]
 proj={};K={}
 def add(z):
  while z:
   j=z.bit_length()-1
   if j not in K:K[j]=z;break
   z^=K[j]
 add((1<<q)-1)
 for p,r in product(range(w),repeat=2):
  raw=[x for x in range(q)if A[p][x]&B[r][x]]
  residual=[x for x in range(q)if ((A[p][x]&B[r][x])^int(p==r and x!=0))]
  proj[p,r]=[]
  for i in range(q):
   v=0;z=0
   for x in raw:v|=1<<(x^i)
   for x in residual:z|=1<<(x^i)
   proj[p,r].append(v);add(z)
 d=len(K);assert 2*d<=q
 cols=[sum(((row>>t)&1)<<j for j,row in enumerate(K.values()))for t in range(q)]
 def bases(seq):
  P={};H=[]
  for t in seq:
   z=cols[t];b=1<<t
   while z:
    i=z.bit_length()-1
    if i not in P:P[i]=(z,b);H.append(t);break
    old,c=P[i];z^=old;b^=c
  return H,P
 rng=Random(8167)
 for _ in range(100):
  seq=list(range(q));rng.shuffle(seq);H0,P0=bases(seq)
  assert len(H0)==d
  rest=[t for t in seq if t not in H0];H1,P1=bases(rest)
  if len(H1)==d:break
 else:raise AssertionError
 def tape(G,T,P):
  W={}
  for i in T:
   z=cols[i];b=1<<i
   while z:
    h=z.bit_length()-1;old,c=P[h];z^=old;b^=c
   assert all(not((b&v).bit_count()&1)for v in K.values());W[i]=b
   assert not b&~sum(1<<g for g in G)
  return G,T,W
 T0=[t for t in range(q)if t not in H0]
 tapes=[tape(list(range(q)),T0,P0),tape(H0+H1,H0,P1)]
 checks=0
 for G,T,W in tapes:
  for i in T:
   for p,r in product(range(w),repeat=2):
    Q=proj[p,r][i]
    for j in T:assert ((W[j]&Q).bit_count()&1)==int(i==j and p==r)
    checks+=len(T)
 # Whole private diagonals on genuinely noncommuting M_2(F2) variables.
 def mul(a,b):
  return ( ((a&1)*(b&1)^(a>>1&1)*(b>>2&1)) |
           (((a&1)*(b>>1&1)^(a>>1&1)*(b>>3&1))<<1) |
           (((a>>2&1)*(b&1)^(a>>3&1)*(b>>2&1))<<2) |
           (((a>>2&1)*(b>>1&1)^(a>>3&1)*(b>>3&1))<<3) )
 assert mul(2,4)!=mul(4,2)
 X,Y=[[[rng.randrange(16)for _ in range(w)]for _ in range(q)]for _ in range(2)]
 def xor(U):
  v=0
  for u in U:v^=u
  return v
 whole=0;nonzero_cross=0
 for G,T,W in tapes:
  vals={}
  for t in G:
   pairs=[(xor(X[i][p]for p in range(w)if A[p][t^i]),
           xor(Y[i][p]for p in range(w)if B[p][t^i]))for i in T]
   private=mul(xor(a for a,b in pairs),xor(b for a,b in pairs))
   diag=xor(mul(a,b)for a,b in pairs)
   # Check explicit literal cross-products on a deterministic subset of gate points.
   if t%47==0:
    cross=xor(mul(a,d)for i,(a,b)in enumerate(pairs)for j,(c,d)in enumerate(pairs)if i!=j)
    assert cross==(private^diag);nonzero_cross+=bool(cross)
   vals[t]=diag
  for i in T:
   z=xor(v for t,v in vals.items()if W[i]>>t&1)
   assert z==xor(mul(a,b)for a,b in zip(X[i],Y[i],strict=True));whole+=1
 assert whole==q and nonzero_cross
 # Explicit repeated physical relative keys, including cross-stage occurrences.
 C=[i|((i.bit_count()&1)<<L)for i in range(q)]
 allbits=(q<<1)-1
 bank={}
 both=set();uses=0
 for c in range(1,q):
  cv=C[c]
  bits=[j for j in range(L+1)if cv>>j&1]
  assert len(bits)>=2
  x=rng.randrange(2*q);y=x^(allbits^cv)
  for _ in range(20):
   u=rng.randrange(q);key=(x,y,c,u);stages=[]
   for stage,(G,T,W) in enumerate(tapes):
    S0=set(T);SG=set(G)
    cand=[i for i in T if i^c in S0 and i^u in SG]
    if not cand:continue
    for bit,i in zip(bits[:2],cand[:2],strict=False):
     t=allbits^(1<<bit);j=i^c;v=i^u;ref=x^(t&C[i])
     assert ref^(t&C[i])==x and ref^(t&C[j])^t==y
     vals=(tuple(A[p][v^i]for p in range(w)),tuple(B[r][v^j]for r in range(w)))
     assert vals==(tuple(A[p][u]for p in range(w)),tuple(B[r][u^c]for r in range(w)))
     if key in bank:assert bank[key]==vals
     bank[key]=vals;uses+=1;stages.append(stage)
   if len(set(stages))>1:both.add(key)
 assert both and uses>len(bank)
 return dict(q=q,ell=L,s=s,orbit_sizes=sizes,full_shadow_size=len(D),actual_binary_dimension=d,
   helper_ranks=[len(H0),len(H1)],ordered_matched_coefficients=checks,gates_before_shared_bank=q+2*d,
   integrated_noncommutative_binary_outputs=whole,nonzero_sampled_cross_sums=nonzero_cross,
   relative_bank_keys=len(bank),relative_bank_uses=uses,keys_seen_in_both_stages=len(both))
def main():
 U=run();print(U,flush=True)
 (HERE/'TRACE-LANE-FIXED-BINARY-LEADING-ONE-REPLAY.json').write_text(json.dumps(U,indent=2)+'\n')
if __name__=='__main__':main()
