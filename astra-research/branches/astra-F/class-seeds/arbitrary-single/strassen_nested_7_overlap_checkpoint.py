#!/usr/bin/env python3
"""Check that each nested-C49 removal mask is accounted for exactly once."""
from pair49_shrink import *
def readlines(p):
    if p.exists():
        for l in p.read_text().splitlines():
            try:yield json.loads(l)
            except json.JSONDecodeError:continue
def run(r):
    F=json.loads((H/f'pair49_deep_removals_classified_n{r}_nested7.json').read_text())
    l=(H/f'strassen_nested_7_n{r}_peel.log').read_text().splitlines()[-1].split()
    assert l[0]=='pruned' and l[2:4]==['still','deep'] and l[5]=='peeled' and l[7]=='remaining' and l[9]=='total'
    pruned,deep,peeled,not_peelable,total=map(int,[l[j] for j in (1,4,6,8,10)])
    assert pruned+deep==total==math.comb(49,r) and peeled+not_peelable==deep
    universe={m for d in F for m in d['masks']}
    assert len(universe)==sum(len(d['masks']) for d in F)==not_peelable
    J=set();C=Counter();candidates=[]
    def put(z,q):
        s=set(q);assert s<=universe
        C[z]+=len(s-J);J.update(s)
    for n in (f'strassen_nested_7_n{r}_local.jsonl',f'strassen_nested_7_n{r}_low.jsonl'):
        for d in readlines(H/n):
            i=d['type'];assert F[i]['masks']==d['masks']
            if d.get('models'):candidates.append(i)
            if not d['closed']:continue
            if d.get('reason')=='plane_DRAT':
                assert 's VERIFIED' in (H/d['same_mode']['DRAT_verified']).read_text()
            if d.get('reason')=='all_possible_ranks':
                X=d['rank_records'];assert [x['rank'] for x in X]==list(range(d['interval_start'],r))
                assert all(x.get('reason') for x in X)
                for x in X:
                    if x['reason']=='plane_DRAT':
                        assert 's VERIFIED' in (H/x['same_mode']['DRAT_verified']).read_text()
            put(d.get('reason','ordinary_Koszul'),d['masks'])
    if r==13:
        f=H/'strassen_nested_7_n13_additivity.json'
        if f.exists():
            add=json.loads(f.read_text());assert add['source']=='https://arxiv.org/abs/1902.06582'
            for d in add['types']:
                i=d['type'];assert F[i]['rank_type']==[8]*3 and d['masks']==len(F[i]['masks'])
                V=d['proof_by_blocks'];assert [p['rank'] for p in V]==[7,6] and d['rank']==13
                assert all(p['tested']==p['candidate_subspaces'] and p['contains_target'] is None for p in V)
                B=H/f'strassen_nested_7_n13_block_cp_type{i}.json'
                if B.exists():assert json.loads(B.read_text())['result'] is False
                put('direct_sum_additivity',F[i]['masks'])
    if r==12:
        for f in H.glob('local_factor_code_isom_n11_type*_m*.json'):
            d=json.loads(f.read_text());i=d['type']
            assert F[i]['rank_type'][d['mode']]==7 and d['rank']==11
            if d['full_census'] and d['counts'].get('impossible',0)==d['class_count']:
                assert len(d['models'])==d['class_count'] and all(x[1]=='impossible' for x in d['models'])
                put('factor_code_exclusion',F[i]['masks'])
    Y={'radius':r,'total':total,'pruned':pruned,'deep':deep,'peeled':peeled,'not_peelable':not_peelable,
       'local_types':len(F),'proved':dict(C),'remaining':len(universe-J),'candidate_types':sorted(set(candidates)),
       'remaining_by_type':[(i,len(set(d['masks'])-J)) for i,d in enumerate(F) if set(d['masks'])-J]}
    print(Y,flush=True)
    (H/f'strassen_nested_7_n{r}_checkpoint.json').write_text(json.dumps(Y,separators=(',',':'))+chr(10))
if __name__=='__main__':
    for r in map(int,sys.argv[1:] or (11,12)):run(r)
