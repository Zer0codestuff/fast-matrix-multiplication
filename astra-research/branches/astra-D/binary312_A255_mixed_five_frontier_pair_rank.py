"""Exact binary paired-basis replay for every fixed-W nonlinear frontier scheme."""
from pathlib import Path
import json,sys
from itertools import product
from collections import Counter
from binary312_trade_census import bits,exact,target
from binary312_pair_dep import pair
from binary312_patch_relations import reduce

def run(out,paths):
    seen=set();counts=Counter();done=0
    for p in paths:
      for zz in json.loads(p.read_bytes())['genuine']:
        T=tuple(map(tuple,zz['scheme']))
        if T in seen:continue
        seen.add(T);assert len(T)==313 and exact(T)==target
        for h in range(3):
          E={}
          for i,T0 in enumerate(T):
            z=pair(T0,h);r=1<<i
            while z:
                j=z.bit_length()-1
                if j not in E:E[j]=(z,r);break
                u,v=E[j];z^=u;r^=v
            else:
                ids=list(bits(r));PT=T[i][h];S=[]
                for j,t in enumerate(T):
                    if j==i:continue
                    a=list(t)
                    if r>>j&1:a[h]^=PT
                    S.append(tuple(a))
                U=tuple(sorted(reduce(S)));assert len(U)<313 and exact(U)==target
                W=dict(products=len(U),axis=h,relation_support=ids,source=p.name,source_record=zz.get('slots',zz.get('slotset')),scheme=U)
                out.with_name(out.stem+'_WIN.json').write_text(json.dumps(W));print('WIN',len(U),h,ids,p.name,flush=True);return
          assert len(E)==313
          counts[h]+=1
        done+=1
        if done%100==0:print(done,dict(counts),flush=True)
    data=dict(distinct_schemes=done,full_rank_pair_axes=counts,sources=[p.name for p in paths])
    out.write_text(json.dumps(data,indent=2)+'\n');print(data,flush=True)
if __name__=='__main__':run(Path(sys.argv[1]),list(map(Path,sys.argv[2:])))
