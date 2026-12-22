#!/usr/bin/env python3
"""Replay stored witnesses only, without invoking the expansion or benchmark search."""
import gzip,hashlib,json,sys,subprocess
from pathlib import Path
H=Path(__file__).resolve().parent
def replay(p):
    data=p.read_bytes()
    obj=json.loads(gzip.decompress(data));s=obj['shape'];r=obj['products']
    Z=[f'{s[0]} {s[1]} {s[2]} {r}']
    assert len(obj['factors'])==3 and all(len(g)==r for g in obj['factors'])
    for row in zip(*obj['factors'],strict=True):
        for v in row:
            assert v and all(type(i) is int and type(c) is int for i,c in v)
            Z.append(f'{len(v)} '+' '.join(str(i)+' '+str(c)for i,c in v))
    x=subprocess.run([str(H/'check.run')],input='\n'.join(Z)+'\n',text=True,check=True,capture_output=True)
    stats=list(map(int,x.stdout.split()));e=obj['check']
    assert stats==[*s,r,e['all_ordered_coefficients'],e['sparse_3fold_accumulations'],e['no_wrap_bound'],0,0]
    print(p.name,hashlib.sha256(data).hexdigest(),stats)
if __name__=='__main__':
    P=[Path(u)for u in sys.argv[1:]]
    if not P:P=sorted(H.glob('certificate-*.json.gz'))+sorted(H.glob('control-*.json.gz'))
    for p in P:replay(p)
