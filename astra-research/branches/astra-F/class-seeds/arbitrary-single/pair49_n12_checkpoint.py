#!/usr/bin/env python3
"""Check exact partition and summary of all DPS201 radius-twelve masks."""
from local_koszul_bounds import *

def main():
    F=json.loads((H/'pair49_deep_removals_classified_n12.json').read_text())
    W=json.loads((H/'pair49_deep_removals_0_n12_split_drop.json').read_text())
    K=[tuple(map(int,l.split())) for l in (H/'pair49_deep_removals_0_n12.txt').read_text().splitlines()]
    O={j[0]:j[1:] for j in K};assert len(O)==len(K)==22180
    assert {u for d in F for u in d['masks']}==set(O) and sum(len(d['masks']) for d in F)==len(K)
    safe={u[0] for u in W['closed']};assert safe<=set(O) and W['tested']==len(O)
    deep=json.loads((H/'pair49_deep_n12_deepest_general_koszul.json').read_text())
    i=deep['type'];assert F[i]['rank_type']==[7,7,7]
    T=F[i]['terms'];R=[7]*3
    assert deep['terms']==T and deep['baseline'][0][0]==11
    assert [rank_bounds(*projected(T,R,0,[u]))[0][0] for u in range(1,128)]==[x[0] for _,x in deep['one_direction'][0][2]]
    possible={u for u,x in deep['one_direction'][0][2] if x[0]==10}
    assert len(possible)==15
    for a,b in [(2,17),(17,72),(5,74),(20,74),(2,91)]:
        Q,r=projected(T,R,0,[a,b]);assert full_map(Q,r,0,2)==61
        possible-={a,b,a^b}
    assert len(possible)==8
    Z=set(deep['masks']);assert Z==set(F[i]['masks'])-safe and len(Z)==1
    safe|=Z
    initial=len(safe)
    done={}
    for l in (H/'pair49_n12_local_fano.jsonl').read_text().splitlines():
        try:x=json.loads(l)
        except json.JSONDecodeError:continue
        if x['status']!='complete':continue
        j=x['type'];assert j not in done;done[j]=x
        assert F[j]['rank_type']==x['rank_type'] and max(x['rank_type'])==8
    X=set();ct=Counter()
    for j,d in done.items():
        Y=set(F[j]['masks'])-safe
        assert len(Y)==d['weight'] and not (Y&X)
        if not d['local']:
            X|=Y;ct['types_no_binary']+=1
        else:
            ct['types_binary']+=1;ct['binary_masks']+=len({u['mask'] for u in d['ambient']})
            ct['mod4_compatible']+=sum(u['mod4'] for u in d['ambient'])
    rest=set(O)-safe-X
    counts={'censused':len(O),'two_mode_split':initial-1,'koszul_deepest':1,'fano_no_binary':len(X),'remaining':len(rest),'types_total':len(F),'types_completed':len(done),**ct}
    print(counts,flush=True)
    (H/'pair49_n12_checkpoint.json').write_text(json.dumps({'counts':counts,'remaining':sorted(rest)},separators=(',',':'))+chr(10))
if __name__=='__main__':main()
