"""Apply the exact batch and Horn proof to the sparse-circuit width-five census."""
import argparse,collections,time
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);opt=p.parse_args()
deadline=time.monotonic()+opt.seconds
S=Path('fmm_a859_rational_helper_horn_sectors.py').read_text().split('out=collections.defaultdict(list);counts=collections.Counter()')[0]
exec(S,globals())
old={tuple(map(int,x.split()[1:]))for x in Path('FMM-A927-rational-double-cover-h4-complete.log').read_text().splitlines()if x.startswith('candidate ')}
assert old==set(H)
F=Path('FMM-A927-rational-double-cover-h5-complete.log').read_text().splitlines()
assert F[-1].startswith('FINAL complete')
H5=[tuple(map(int,x.split()[1:]))for x in F if x.startswith('candidate ')]
assert len(set(H5))==len(H5)==395
out=collections.defaultdict(list)
for S0 in H5:
    if time.monotonic()>=deadline:break
    z,q=check(S0)
    assert z!='peel',S0
    if z=='batch':out['batch'].append([S0,q]);continue
    b,W=rc(S0);out['horn_closed'if b else 'open'].append(dict(helpers=S0,profiles=W,
             quotient_ranks=[rank0(C[k][j]for j in S0)for k in range(3)]))
for k,L in out.items():print(k,len(L),flush=True)
signature=collections.Counter(tuple(D['quotient_ranks'])for D in out['open'])
print('OPEN_QUOTIENT_RANKS',dict(signature),'processed',sum(map(len,out.values())),flush=True)
for C in out['open']:
    print('open',C['helpers'],C['quotient_ranks'],[(j['mode'],j['valid_splits'],len(j['forced_kernel']))for j in C['profiles']],flush=True)
with Path('FMM-A928-widthfive-rational-batch-horn.json').open('x')as file:
    json.dump(dict(packet=I,result=out,circuit_candidates=len(H5),complete=sum(map(len,out.values()))==len(H5)),
              file,indent=2,default=str);file.write('\n')
