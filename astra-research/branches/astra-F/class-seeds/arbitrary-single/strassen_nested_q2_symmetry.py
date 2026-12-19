#!/usr/bin/env python3
"""Verify nested Strassen squared lower-quota replay and all six mode transports."""
from pair49_shrink import *
from itertools import permutations
p=H/'strassen_nested_seed49_5081.json'
U=json.loads(p.read_text())[7];F=list(map(tuple,U['terms_mod2']));assert len(F)==49
assert U['kept_plain_leaves']==7 and [len({t[m] for t in F}) for m in range(3)]==[49]*3
T={t:i for i,t in enumerate(F)};tr=lambda x:sum(1<<((i%4)*4+i//4) for i in bits(x))
assert xor_words(rank1(*x,shape) for x in F)==goal
witnesses=[]
for S in permutations(range(3)):
    parity=sum(S[a]>S[b] for a,b in combinations(range(3),2))%2
    W=[tuple(tr(t[m]) if parity else t[m] for m in S) for t in F]
    assert set(W)==set(F) and xor_words(rank1(*x,shape) for x in W)==goal
    witnesses.append({'mode_permutation':S,'transpose_all':bool(parity),'terms':[T[x] for x in W]})
A=json.loads((H/'strassen_nested_pair_escape_5081_7.json').read_text())
assert not A['candidates']
U0=(H/'strassen_nested_pair_plane_5081_7_0_q2_full.log').read_text()
assert '7 0 rank3 enumeration 31108 ' in U0 and '7 0 rank2 opposite complete 1478 ' in U0
assert 'binary48' not in U0
B=json.loads((H/'strassen_nested_pair_plane_5081_7_0_q2_twobuckets.json').read_text())
assert B['mode']==0 and B['counts']['planes']==18540 and not B['candidates']
C=json.loads((H/'strassen_nested_pair_escape_q2_support_7.json').read_text())
assert len(C)==3 and all(not x['thin'] and not x['rooks'] for x in C)
print('six verified mode transports; one exact representative q<=2 excluding rank<=48',flush=True)
(H/'strassen_nested_q2_symmetry.json').write_text(json.dumps({'term_count':49,'shape':shape,'witnesses':witnesses,'coverage':'q<=2 in each native mode, nested seed id 7'},separators=(',',':'))+chr(10))
