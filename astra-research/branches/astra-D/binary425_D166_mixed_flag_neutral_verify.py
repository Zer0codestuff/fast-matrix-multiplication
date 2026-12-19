"""Independent exact parity replay and diversified continuation of two-axis codim 1+2 bank."""
from binary425_D142_oblique_neutral_pool import *
import binary425_D142_oblique_neutral_pool as B
from collections import Counter,defaultdict
import random
B.SRC=json.loads(Path('binary425-D151-one-plus-two-catalog-verified.json').read_text())['sources']
P=Path('binary425-D151-one-plus-two-restriction-final.log')
A={};cnt=Counter()
for r in nearflags(P):
    cnt[r['source_id']]+=1
    assert r['rank']==33
    A.setdefault(tuple(sorted(r['terms'])),r)
N=Counter(r['source_id'] for r in A.values())
print('exact independently verified',sum(cnt.values()),'unique',len(A),N,'raw_by_source',cnt,flush=True)
B0=defaultdict(list)
for r in A.values():B0[r['source_id'],tuple(r['chart'])].append(r)
rng=random.Random(551521126);Z=[]
for k,v in sorted(B0.items()):
    Q=set()
    for r in rng.sample(v,min(29,len(v))):
        q=profiles(r['terms'])
        if q in Q:continue
        Q.add(q);Z.append(r)
print('distinct sampled profile + flags',len(Z),Counter(r['source_id']for r in Z),flush=True)
Path('binary425-D166-two-axis-codim12-verified-pool.json').write_text(json.dumps({'shape':[4,2,5],'pool':Z},separators=(',',':'))+'\n')
with Path('binary425-D166-two-axis-codim12-verified-pool.txt').open('w')as f:
    print(len(Z),file=f)
    for r in Z:
        print('4 2 5 33',file=f)
        for a in range(3):
            for t in r['terms']:
                print(*((t[a]>>j)&1 for j in range((8,10,20)[a])),file=f)
