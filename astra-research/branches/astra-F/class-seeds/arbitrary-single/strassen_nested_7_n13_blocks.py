#!/usr/bin/env python3
"""Identify the algebra/geometry of the four-dimensional centroid summands."""
from strassen_nested_7_n13_centroid import *
def coord(T,R):
  route=[];rho=[];embed=[]
  for m in range(3):
    K={};Q=[]
    for t in T:
      v=t[m];w=0
      while v:
        j=v.bit_length()-1
        if j not in K:
          u=1<<len(K);K[j]=(v,w^u);Q.append(t[m])
          break
        z,c=K[j];v^=z;w^=c
    d=len(K);rho.append(d);D=[]
    for t in T:
      x=t[m];v=0
      while x:
        q=x.bit_length()-1;u,z=K[q];x^=u;v^=z
      D.append(v)
    route.append(D);embed.append(Q)
    assert all(xor_words(Q[j] for j in bits(x))==t[m] for x,t in zip(D,T))
  return [r for r in zip(*route) if all(r)],rho,embed
def slice_chart(T,R):
  n=R[0];assert R==[n,n,n]
  M=[[xor_words(t[1] for t in T if t[0]>>j&1 and t[2]>>k&1) for j in range(n)] for k in range(n)]
  S=[tuple(xor_words(M[g][j] for g in bits(k)) for j in range(n)) for k in range(1<<n)]
  H=Counter(len(system_cols(s)) for s in S)
  inv=next((x for x in S if len(system_cols(x))==n),None)
  def mul(A,B):return tuple(xor_words(B[j] for j in bits(x)) for x in A)
  if not inv:return {'rank_hist':H,'invertible':False}
  Y=[list(system_cols(inv).values())]
  P={}
  for i,t in enumerate(inv):
    v=1<<i
    while t:
      j=t.bit_length()-1
      if j not in P:P[j]=(t,v);break
      u,w=P[j];t^=u;v^=w
    assert t
  def solve(t):
    x=0
    while t:
      u,v=P[t.bit_length()-1];t^=u;x^=v
    return x
  W=tuple(solve(1<<i) for i in range(n))
  assert mul(W,inv)==tuple(1<<i for i in range(n))
  Q=set(mul(W,s) for s in S)
  closed=all(mul(x,y) in Q for x,y in product(Q,repeat=2))
  p=[u for u in range(1,1<<n) if len(system_cols(sum(((r&u).bit_count()%2)<<j for j,r in enumerate(M)) for M in Q))==n]
  return {'rank_hist':H,'invertible':True,'algebra':closed,'cyclic_vectors':p,'matrices':sorted(Q)}
if __name__=='__main__':
    F=json.loads((H/'pair49_deep_removals_classified_n13_nested7.json').read_text())
    out=[]
    for i,b,L in json.loads((H/'strassen_nested_7_n13_centroid.json').read_text()):
      if not L:continue
      d=F[i];blocks=[]
      for _,j,P in L:
        T,R,W=coord([tuple(xor_words(P[m][k] for k in bits(t[m])) for m in range(3)) for t in d['terms']],d['rank_type'])
        assert R==j
        K=rank_bounds(T,R)[0]
        u=slice_chart(T,R)
        print(i,j,K,u,flush=True)
        blocks.append({'terms':T,'shape':R,'rank_bound':K,'profile':u,'embedding':W})
      out.append({'type':i,'blocks':blocks})
    (H/'strassen_nested_7_n13_blocks.json').write_text(json.dumps(out,separators=(',',':'))+chr(10))
