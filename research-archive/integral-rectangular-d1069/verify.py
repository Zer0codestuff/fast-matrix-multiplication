#!/usr/bin/env python3
"""Portable exact verifier of the six ordered coefficient tapes and DAGs."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip,json,os,shlex,subprocess
P=Path(__file__).resolve().parent
def read(name,pin):
    raw=(P/name).read_bytes()
    assert sha256(raw).hexdigest()==pin
    return json.loads(gzip.decompress(raw))
def coeff_add(a,b,s):
    c=dict(a)
    for k,v in b.items():
        w=c.get(k,0)+s*v
        if w:c[k]=w
        elif k in c: del c[k]
    return c
def dag(stage):
    d=stage['inputs'];V=[{}]+[{i:1}for i in range(d)]
    for op,a,b in stage['gates']:
        assert op in ('+','-') and 0<=a<len(V) and 0<=b<len(V)
        V.append(coeff_add(V[a],V[b],1 if op=='+' else -1))
    assert all(0<=j<len(V)for j in stage['outputs'])
    return [V[j]for j in stage['outputs']]
def sign(u,v):
    if u==v:return 1
    assert u=={k:-c for k,c in v.items()}
    return -1
def replay(row,check):
    D=read(row['artifact'],row['sha256'])
    E=read(row['addition_schedule'],row['addition_schedule_sha256'])
    m,n,p=D['shape'];r=D['products']
    assert [m,n,p]==row['shape'] and r==row['products']
    assert len(D['factors'])==3 and all(len(f)==r for f in D['factors'])
    pts=[f'{m} {n} {p} {r}']
    for slot in zip(*D['factors']):
        for a in slot:
            assert a and all(type(k)is int and type(v)is int for k,v in a)
            pts.append(f'{len(a)} '+' '.join(str(k)+' '+str(v)for k,v in a))
    got=subprocess.run([str(check)],input=chr(10).join(pts)+chr(10),text=True,check=True,capture_output=True)
    stats=list(map(int,got.stdout.split()))
    assert stats==[m,n,p,r,row['all_ordered_coefficients'],row['sparse_3fold_accumulations'],row['no_wrap_bound'],0,0]
    X=E['stages'];dims=[m*n,n*p,r]
    assert [X[k]['inputs']for k in ('A','B','out')]==dims
    A,B,C=(dag(X[k]) for k in ('A','B','out'))
    assert len(A)==len(B)==r and len(C)==m*p
    Z=[{}for _ in range(r)]
    for i,rs in enumerate(C):
        for j,c in rs.items():Z[j][i]=c
    for a,b,c,(u,v,w) in zip(A,B,Z,zip(*D['factors']),strict=True):
        assert sign(a,dict(u))*sign(b,dict(v))*sign(c,dict(w))==1
    adds=[len(X[k]['gates'])for k in ('A','B','out')]
    assert adds==row['add_sub_by_stage'] and sum(adds)==row['add_sub_total']
    print(row['artifact'],stats[4],'exact coefficients;',sum(adds),'add/sub',flush=True)
ledger=json.loads((P/'comparison.json').read_text())
with TemporaryDirectory() as t:
    check=Path(t)/'check'
    subprocess.run(shlex.split(os.environ.get('CXX','c++'))+
                   ['-O3','-std=c++20',str(P/'check.cpp'),'-o',str(check)],check=True)
    for row in ledger['witness_and_control_replays']:replay(row,check)
