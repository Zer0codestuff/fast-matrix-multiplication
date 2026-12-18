#!/usr/bin/env python3
"""Download only explicitly validated numeric factor tables from the authors' pinned tree."""
from pathlib import Path
import json,re,urllib.request
from concurrent.futures import ThreadPoolExecutor
D=Path(__file__).resolve().parent
sha=json.loads((D/'plinopt_main_commit.json').read_text())['sha'];assert re.fullmatch('[a-f0-9]{40}',sha)
index=json.loads((D/'plinopt_data_index.json').read_text())
names={f['name'] for f in index if re.fullmatch(r'4x4x4_48[A-Za-z0-9_-]*_[LRP]\.sms',f['name'])}
strata={i[:-6] for i in names if all(i[:-6]+'_'+a+'.sms' in names for a in 'LRP')}
download=sorted(i for i in names if i[:-6] in strata)
def copy(name):
    with urllib.request.urlopen(f'https://raw.githubusercontent.com/jgdumas/plinopt/{sha}/data/{name}',timeout=15) as f:
        x=f.read(250000)
    assert len(x)<250000 and b'0 0 0' in x
    (D/name).write_bytes(x);return name
with ThreadPoolExecutor(max_workers=4) as E:
    N=list(E.map(copy,download))
print(len(N),'tables; complete L/R/P prefixes',len(strata),'commit',sha)
