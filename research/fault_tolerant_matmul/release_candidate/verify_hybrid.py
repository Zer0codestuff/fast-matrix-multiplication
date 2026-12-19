"""Exact clean-path optimum with both fresh scalar linear checks and direct original-product repeats."""
import json, tempfile, subprocess, sys
from pathlib import Path
from math import gcd
from verify import D,M,W,sign_normal
H=[(v[:7],v[7:]) for v in [list(map(int,l.split())) for l in (D/'near3lift.txt').read_text().splitlines()]]
assert len(H)==3 and all(len(b)==9 for a,b in H)
sigs=[[sum(a[z%7]*b[z//7]*c for z,c in enumerate(w)) for a,b in H] for w in W]
uncovered=[i for i,v in enumerate(sigs) if not any(x%2 for x in v)]
assert uncovered==[53,109,148,205] and all(gcd(*v)==1 for i,v in enumerate(sigs) if i not in uncovered)
assert len({sign_normal(W[i]) for i in uncovered})==3
if '--checks-only' not in sys.argv:
    with tempfile.TemporaryDirectory() as td:
        tmp=Path(td);(tmp/'raw313.txt').write_text('313\n'+'\n'.join(' '.join(map(str,row)) for row in W)+'\n')
        for src,args,code in [('pairmiss.cpp',[],0),('near3raw.cpp',['3'],1)]:
            p=tmp/src.removesuffix('.cpp')
            subprocess.run(['c++','-O3','-std=c++17',str(D/src),'-o',str(p)],check=True)
            out=subprocess.run([str(p),*args],cwd=tmp,capture_output=True,text=True)
            assert out.returncode==code
            if src.startswith('pair'):
                fields=out.stdout.split();assert fields[:6]==['k1','minimum','115','k2','minimum','29']
                assert int(fields[-1])+int(fields[-4])==64897*64898//2
            else:
                assert not out.stdout and out.stderr.strip().splitlines()[-1]=='EXHAUSTED right triples=22369536 unary survivors=9714306 left completions before pruning=252582185574 full survivors=0'
print(json.dumps(dict(binary_min_unhit_physical_products_by_separable_queries=[313,115,29,4],universal_unhit_physical_positions=uncovered,primitive_remaining_physical_positions=309,clean_lower_and_upper_with_trusted_linear_operations=338,independent_scan_executed='--checks-only' not in sys.argv),indent=2))
