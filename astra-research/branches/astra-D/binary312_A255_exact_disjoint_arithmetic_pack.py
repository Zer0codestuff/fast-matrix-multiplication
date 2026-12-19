"""Combine certified local integral lifts in an exact weighted-disjoint packing."""
from pathlib import Path
from functools import lru_cache
from collections import defaultdict,Counter
import json,sys,hashlib
from verify_tensor import read,check

def run(root,output):
 A=json.loads(Path('../astra-A/FMM-A255-native313-fixed-W-tangent-ternary-EXACT.json').read_text())
 D=json.loads(root.read_text());best={}
 for z in D:
   for q in z['results']:
       if 'artifact'not in q or q['obj'][0]!=1:continue
       i=tuple(q['changed']);s=4725-q['exact']['naive_additions_total']
       if s<=0:continue
       if i not in best or s>best[i][0]:best[i]=(s,q)
 groups=[(tuple(i),s,q)for i,(s,q) in best.items()];C=[sum(1<<j for j in i)for i,_,q in groups]
 M=[sum(1<<j for j,c in enumerate(C)if b&c)for b in C]
 def S(x):
   while x:
      y=x&-x;yield y.bit_length()-1;x^=y
 @lru_cache(maxsize=None)
 def dfs(P):
    if not P:return 0,()
    G=defaultdict(list)
    for k in S(P):
      for j in groups[k][0]:G[j].append(k)
    j,V=max(G.items(),key=lambda z:len(z[1]));delj=sum(1<<i for i in V)
    val,W=dfs(P&~delj)
    for i in V:
      f,Q=dfs(P&~M[i]);f+=groups[i][1]
      if f>val:val,W=f,(i,*Q)
    return val,W
 s,I=dfs((1<<len(C))-1);T={k:[list(r)for r in A[k]]for k in 'uvw'};T.update(n=A['n'],m=A['m'])
 U=[]
 for i in I:
    P,delta,q=groups[i];J=json.loads(Path(q['artifact']).read_text())
    assert all(J['w'][i]==A['w'][i] for i in range(313))
    real={i for i in range(313)if any(J[k][i]!=A[k][i]for k in 'uvw')}
    assert real==set(P) and not real&set(U)
    U.extend(P)
    for j in P:
       for k in 'uv':T[k][j]=J[k][j]
 Q=output.with_name(output.stem+'_m313_direct'+str(4725-s)+'.json')
 Q.write_text(json.dumps(T,separators=(',',':'))+'\n')
 shape,terms,_,_,sha=read(Q);z=check(shape,terms,'ZT')
 assert z['active_products']==313 and not z['violations'] and z['naive_additions_total']==4725-s
 out=dict(candidate_masks=len(groups),exact_pack_states=dfs.cache_info().currsize,patches=[dict(slots=groups[i][0],saving=groups[i][1],artifact=groups[i][2]['artifact'])for i in I],sha=sha,verification=z,artifact=Q.name)
 output.write_text(json.dumps(out,indent=2)+'\n');print(out,flush=True)
if __name__=='__main__':run(Path(sys.argv[1]),Path(sys.argv[2]))
