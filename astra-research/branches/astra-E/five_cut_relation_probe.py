"""E09: extract the remaining five-cut dependencies in symbolic source orbits."""
from collections import defaultdict, Counter
from fractions import Fraction
from pathlib import Path
import json,sys
from five_cut_transport import get_seed,construct_prefix,cut_recipe,labels,symbolic,merge_two,replay

HERE=Path(__file__).resolve().parent


def groups_of(work,d,Z):
    g=defaultdict(list)
    for i,raw in enumerate(map(int,work.ids)):g[Z[raw]].append(i)
    return g


def relation_pack(work,Z,rel):
    g=groups_of(work,0,Z)
    a=defaultdict(Counter);pivot=rel['pivot'];cap=dict(rel['relation'])[pivot]
    for i,w in rel['relation']:
        a[Z[int(work.ids[i])]][str(Fraction(w,cap))]+=1
    support=[];multivar=0;partial=0
    for k,c in sorted(a.items()):
        support.append([k,len(g[k]),list(sorted(c.items()))]);multivar+=len(c)>1;partial+=sum(c.values())!=len(g[k])
    return dict(pivot_source_id=int(work.ids[pivot]),pivot_symbol=Z[int(work.ids[pivot])],
                factor=rel['factor'],work_rank=work.rank,orbit_groups=len(a),multi_coeff_orbits=multivar,
                partial_support_orbits=partial,support=support)


if __name__=='__main__':
    d=int(sys.argv[1]) if len(sys.argv)>1 else 15
    seeds,R=get_seed();rec=next(x for name,x in R.items() if x['n']==2*d and x['shape']==[2*d-5,2*d,2*d])
    work=construct_prefix(d,cut_recipe(d,seeds)); Z=[symbolic(v,d) for v in labels(d)]
    summary=[]
    for s in rec['steps']:
        if 'reduce' not in s:continue
        before=work
        packet=[]
        for rel in s['reduce']:
            if len(rel['relation'])>2:packet.append(relation_pack(work,Z,rel))
        work=replay.reduce_group(work,s)
        if len(packet)==1:
            gone=sorted(set(map(int,before.ids))-set(map(int,work.ids)))
            packet[0]['drop_symbols']=[Z[i] for i in gone]
            packet[0]['drop_source_ids']=gone
        summary.extend(packet)
    print(json.dumps(dict(d=d,after_all_rank=work.rank,relations=summary),indent=2))
