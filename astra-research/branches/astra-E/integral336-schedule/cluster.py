#!/usr/bin/env python3
"""Signed pattern banks on a disjoint partition of physical linear coordinates."""
from pathlib import Path
from math import gcd
from collections import Counter
import json,sys,hashlib
from linear import cse,multiply_tapes,reverse,validate,transpose_rows
from flat_baseline import read,check_whole
from hierarchical import data,choices,sparse

FAST=[(1,2,1),(2,2,2)]

def grouped(rows,part,mode=2,norm=2):
    n=sum(map(len,part));assert sorted(i for g in part for i in g)==list(range(n))
    memo={};bank=[];enc=[]
    for r in rows:
        L={}
        for inds in part:
            v=[(i,r[i]) for i in inds if r.get(i)]
            if not v:continue
            v.sort()
            s=gcd(*(a for i,a in v)) if norm==2 else 1
            if v[0][1]<0:s=-s
            v=tuple((i,c//s) for i,c in v)
            if v not in memo:memo[v]=len(bank);bank.append(dict(v))
            L[memo[v]]=s
        enc.append(L)
    t=cse(bank,n,mode,2,normalize=2)
    u=cse(enc,len(bank),mode,2,normalize=2)
    z=multiply_tapes(t,u);validate(z,rows)
    return z, dict(bank_forms=len(bank),bank_gates=len(t['gates']),mix_gates=len(u['gates']))

def partitions():
    def rect(m,n):
       return [[(i+r)*8+j+s for r in range(m)for s in range(n)] for i in range(0,8,m)for j in range(0,8,n)]
    for m,n in [(2,2),(4,2),(2,4),(1,8),(8,1),(4,4),(2,8),(8,2),(1,4),(4,1)]:
        yield 'rect%d-by-%d'%(m,n),rect(m,n)
    for row in (1,2,4):
        for col in (1,2,4):
            if row==col==1:continue
            group={}
            for r in range(8):
                for c in range(8):
                    group.setdefault((r%row,c%col),[]).append(r*8+c)
            yield "mod%d-by-%d"%(row,col),list(group.values())
def main():
    for s in map(int,sys.argv[1:] or [1047]):
        src,sha=read(s);pre,dec,osh=data(s)
        records=[]; circuits=[];params=[]
        for a in range(3):
            leaf=choices(pre[a],dec[a],'min-local')
            b=[r for B,_ in leaf for r in sparse(B)]
            c=[{4*i+j:v for j,v in r.items()} for i,(_,X) in enumerate(leaf)for r in sparse(X)]
            decode=cse(c,192,2,2,normalize=2)
            hist=[];best=None;info=None
            for tag,part in partitions():
                for mode in (2,1):
                    for orientation in (False,True) if a==2 else (False,):
                        if orientation:
                            # reverse the prepared matrix has a different coordinate width:
                            # reverse physical-bank supply later, never alter equations.
                            continue
                        q,meta=grouped(b,part,mode)
                        q=multiply_tapes(q,decode)
                        if a==2:q=reverse(q)
                        z=dict(group=tag,mode=mode,score=len(q['gates']),**meta)
                        hist.append(z)
                        if info is None or z['score']<info['score']:best=q;info=z
                print(s,a,tag,min(u['score'] for u in hist if u['group']==tag),flush=True)
            circuits.append(best);params.append(info);records.append(hist)
        check_whole(src,sha,*circuits,dict(method='48 literal outer maps + local support banks',perleg=params,outersha=osh),Path(__file__).with_name(f'cluster-{s}-certified.json'))
        p=Path(__file__).with_name(f'cluster-{s}-scout.json')
        p.write_text(json.dumps(records,separators=(',',':'))+'\n')
        print(p,hashlib.sha256(p.read_bytes()).hexdigest())
if __name__=='__main__':main()
