#!/usr/bin/env python3
"""Reproduce public mathematical witnesses used in the paper. No network or Maple execution.

Alekseev–Smirnov, Theorem 1 (DOI 10.4213/spm47), mathematical Laurent triads
transcribed below. The independent Hopcroft–Kerr replay accepts the public
Lille .mpl.bz2 files as optional local input, and checks their fixed hashes.
The Smith checks use only integral unit pivots. All target checks are exact over integers.
"""
import argparse, ast, bz2, hashlib, itertools, json, re
from pathlib import Path
from collections import defaultdict
from itertools import product

if not __debug__:
    raise SystemExit("Run with Python assertions enabled.")


def triples(s): return [tuple(map(int,t.split(','))) for t in s.split()]

As=[
 "12,1,-1 22,0,1 42,0,1","12,1,1 22,0,-1",
 "11,2,1 12,1,1 21,1,-1 22,0,-1 42,0,-1",
 "41,1,-1 12,1,-1 22,0,1 42,0,1","42,0,1","21,0,1",
 "31,2,1 32,1,1 42,0,1","31,1,1 31,2,1 41,0,1",
 "32,1,1 42,0,1","11,2,1 22,0,1","21,0,1 22,0,1",
 "32,1,1 31,1,-1 42,0,1 41,0,-1","22,0,1"]
Bs=[
 "11,0,-1 22,0,1","21,1,-1 22,0,1","11,0,1",
 "11,0,-1 21,1,1","22,0,1","11,1,-1 21,1,1 12,0,1",
 "12,0,1 21,1,-1","11,1,1 12,0,1 21,2,-1",
 "12,0,-1 21,1,1 22,1,1","12,0,1 21,2,-1 22,1,1",
 "12,0,1 21,1,1","12,0,1","12,0,1"]
Cs={
 11:"1,-2,-1 2,-2,-1 3,-2,1 5,-2,1 6,-2,-1 11,-2,1 13,-2,-1",
 21:"6,-1,-1 11,-1,1 13,-1,-1",
 31:"1,-2,1 2,-2,1 4,-2,-1 5,-2,-1 7,-2,-1 8,-2,1 12,-2,1",
 41:"1,-1,-1 2,-1,-1 4,-1,1 5,-1,1",
 12:"2,-1,1 10,-2,1 13,-2,-1",
 22:"1,0,1 3,0,-1 5,0,-1 6,0,1",
 32:"5,-1,-1 7,-2,1 9,-2,1",
 42:"5,0,1 8,0,1"}

def unit_factors(matrix):
    """Split off integral unit pivots. Fail if a nonzero residual has no unit."""
    rows = [r[:] for r in matrix if any(r)]
    factors = []
    while rows:
        pivot = next(((i, j) for i, row in enumerate(rows)
                      for j, x in enumerate(row) if abs(x) == 1), None)
        assert pivot is not None, "A general Smith algorithm would be needed."
        i, j = pivot
        top = rows.pop(i)
        for k, row in enumerate(rows):
            q = row[j] * top[j]
            rows[k] = [x - q*y for x, y in zip(row, top)]
            assert rows[k][j] == 0
        # The isolated pivot column now clears the pivot row by column operations.
        rows = [row for row in rows if any(row)]
        factors.append(1)
    return factors


def smirnov():
    A=[triples(s) for s in As]; B=[triples(s) for s in Bs]; C=[[] for _ in As]
    for coeff, terms in Cs.items():
        for k,e,z in triples(terms): C[k-1].append((coeff,e,z))
    ids=[sorted(set(c for row in mode for c,_,_ in row)) for mode in (A,B,C)]
    labels=list(product(*ids)); index={v:i for i,v in enumerate(labels)}
    assert list(map(len,ids)) == [8,4,8] and len(labels)==256
    L=[[0]*13 for _ in labels]; T=[0]*len(labels); terms=defaultdict(int)
    for i,vecs in enumerate(zip(A,B,C)):
        v0=tuple(min(e for _,e,_ in f) for f in vecs)
        for (a,e,u),(b,f,v),(c,g,w) in product(*vecs):
            mon=(a,b,c); j=index[mon]
            terms[mon,e+f+g]+=u*v*w
            if (e,f,g)==v0: L[j][i]+=u*v*w
    assert all(v==0 for (mon,exp),v in terms.items() if exp<0)
    for i,(a,b,c) in enumerate(labels):
        u,k=divmod(a,10); k2,v=divmod(b,10); u2,v2=divmod(c,10)
        T[i]=int(u==u2 and v==v2 and k==k2)
        assert terms[(a,b,c),0]==T[i]
    supports=[tuple(i for i in range(len(labels)) if L[i][j]) for j in range(13)]
    assert len(set(supports))==13 and all(abs(x) in (0,1) for row in L for x in row) and all(supports)
    f = [unit_factors(L), unit_factors([row+[t] for row,t in zip(L,T)])]
    assert f==[[1]*10,[1]*11]
    return dict(source_doi='10.4213/spm47',products=13,ordered_coefficient_checks=256,all_negative_cancel=True,distinct_primitive_heads=len(set(supports)),smith_primitive=f[0],smith_appended_target=f[1])

HK={3:'1fbe8a519dc73e6a7b8861caac79f19c8ddfc766c39b8ba3357760e9e385b395',4:'25c4a1839168862799d4c7db8a25ab4896a475bd0e21e04f497599f256c53d06'}
def lille(m,directory):
    name=f'2x3x{m}_tensor.mpl.bz2'
    source=(directory/name).read_bytes()
    sha=hashlib.sha256(source).hexdigest(); assert sha==HK[m]
    text=bz2.decompress(source).decode('ascii')
    body=text.split('Tensor:=TriadSet(',1)[1]
    matches=re.findall(r'Matrix\((\d+),\s*(\d+),\s*(\[\[[-0-9,\[\] ]+\]\])\)',body)
    assert len(matches)==3*(15 if m==3 else 20)
    mats=[]
    for r,c,raw in matches:
        M=ast.literal_eval(raw); assert len(M)==int(r) and all(len(row)==int(c) for row in M)
        assert all(type(v) is int and v in (-1,0,1) for row in M for v in row)
        mats.append(M)
    terms=[mats[i:i+3] for i in range(0,len(mats),3)]
    for A,B,C in terms:
        assert (len(A),len(A[0]),len(B),len(B[0]),len(C),len(C[0]))==(2,3,3,m,m,2)
        assert all(any(v for row in X for v in row) for X in (A,B,C))
    checks=0
    for i,j,jj,k,kk,ii in itertools.product(range(2),range(3),range(3),range(m),range(m),range(2)):
        assert sum(A[i][j]*B[jj][k]*C[kk][ii] for A,B,C in terms)==int(i==ii and j==jj and k==kk)
        checks+=1
    return dict(source='https://fmm.univ-lille.fr/'+name,source_sha256=sha,products=len(terms),ordered_coefficient_checks=checks,strict_ternary=True,shape=[2,3,m],desired_shape_by_transpose=[3,2,m])

def main():
    p=argparse.ArgumentParser();p.add_argument('--lille-dir',type=Path);a=p.parse_args()
    results=dict(smirnov=smirnov())
    if a.lille_dir is not None: results['hopcroft_kerr']=[lille(m,a.lille_dir) for m in (3,4)]
    print(json.dumps(results,indent=2))

if __name__=='__main__':main()
