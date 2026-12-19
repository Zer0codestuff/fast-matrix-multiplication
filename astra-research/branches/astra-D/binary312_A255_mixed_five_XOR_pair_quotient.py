"""Look for paired rank drops after two exact global packet exchanges, without full-scale elimination per point."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import json,sys,random
from binary312_trade_census import bits,load_all,exact,target
from binary312_pair_dep import Quotient,pair
from binary312_patch_relations import reduce

def run(opt,paths):
 A=load_all()[0];assert exact(A)==target;n=len(A)
 Q=list(A);X={x:i for i,x in enumerate(Q)};U=(1<<n)-1
 def mask(s):
    v=0
    for t in s:
       j=X.get(t)
       if j is None:j=len(Q);X[t]=j;Q.append(t)
       v^=1<<j
    return v
 D=set()
 for path in paths:
    for g in json.loads(path.read_text())['genuine']:
        T=[tuple(t)for t in g['scheme']];assert exact(T)==target
        D.add(U^mask(T))
 for path in Path('.').glob('binary312_A255_forced_nonlinear_seed_*.in'):
    with path.open()as f:m=int(f.readline());T=[tuple(map(int,L.split()))for L in f]
    assert len(T)==m and exact(T)==target;D.add(U^mask(T))
 D=sorted(D);state={U}
 print('products',len(Q),'directions',len(D),flush=True)
 M=[Quotient([pair(t,h)for t in A])for h in range(3)]
 R=[[(r<<n,b)for r,b in (M[h].reduce(pair(t,h))for t in Q)]for h in range(3)]
 def kill(y,h,S):
    T=[Q[i]for i in bits(y)]
    assert exact(T)==target
    j=S[-1];P=Q[j][h];G=set(S);D0=[]
    for i in bits(y):
       if i==j:continue
       t=Q[i]
       if i in G:t=t[:h]+(t[h]^P,)+t[h+1:]
       D0.append(t)
    Z=tuple(sorted(reduce(D0)))
    assert len(Z)<313 and exact(Z)==target
    opt.with_name(opt.stem+'_WIN.json').write_text(json.dumps(dict(products=len(Z),axis=h,relation=[Q[i]for i in S],scheme=Z)))
    print('WIN',len(Z),h,S,flush=True);raise SystemExit(0)
 def check(y):
    delta=y^U;removed=delta&U;I=list(bits(delta&~U))
    if not I:return
    for h in range(3):
      E={}
      for j in I:
        a,b=R[h][j];z=a|(b&removed);K=1<<j
        while z:
           i=z.bit_length()-1
           if i not in E:E[i]=(z,K);break
           d,e=E[i];z^=d;K^=e
        else:
           S=list(bits(K));u=0
           for k in S:u^=R[h][k][1]
           assert not (u&removed)
           kill(y,h,list(bits(u))+S)
 for x in D:
    y=U^x
    if y.bit_count()==n:state.add(y)
 for x,z in combinations(D,2):
    y=U^x^z
    if y.bit_count()==n:state.add(y)
 print('independently exact two-exchange states',len(state),flush=True)
 for j,y in enumerate(state):
    check(y)
    if j%50000==0:print('paired ranks checked',j,flush=True)
 O=dict(products=len(Q),directions=len(D),tested_states=len(state),all_pair_ranks_full=True)
 opt.write_text(json.dumps(O,indent=2)+'\n');print(O,flush=True)
if __name__=='__main__':run(Path(sys.argv[1]),list(map(Path,sys.argv[2:])))
