#!/usr/bin/env python3
"""Exact infinitesimal stabilizer and weight spectrum at the u=0 boundary."""
from pathlib import Path
import gzip,json
from fractions import Fraction
from itertools import product
from hashlib import sha256
from random import Random
from math import lcm
import numpy as np
from flint import fmpz_mat,fmpq_mat,fmpq
from sympy import Matrix,factor,Rational,Symbol
D=json.loads(gzip.decompress(Path('scout-D1199-DPS48-D887-compact-boundary-residuals.json.gz').read_bytes()))
C=json.loads(Path('scout-D1201-DPS48-boundary-residual-slice-algebra.json').read_text())
out=[]
for k in (0,4,11):
 d,c=D[k],C[k]
 R=np.array([[[Fraction(x)for x in r]for r in p]for p in d['residual']],dtype=object)[np.ix_(*c['coordinate_chart'])]
 den=lcm(*(x.denominator for x in R.flat))
 T=np.array([int(x*den)for x in R.flat],np.int64).reshape(8,8,8)
 A=np.zeros((512,192),np.int64)
 Z=np.zeros((8,8,8),np.int64)
 for a,i,j in product(range(3),range(8),range(8)):
    Y=np.moveaxis(Z.copy(),a,0);Y[i]=np.moveaxis(T,a,0)[j]
    A[:,64*a+8*i+j]=np.moveaxis(Y,0,a).reshape(512)
 H=fmpz_mat(A.tolist());B,rank=H.nullspace();assert rank==3
 V=np.array([[int(B[i,j])for i in range(192)]for j in range(rank)],object).reshape(rank,3,8,8)
 for x in V:
    M=[Matrix(r.tolist())for r in x];tr=[q.trace() for q in M];assert sum(tr)==0
    M=[q-t/8*Matrix.eye(8)for q,t in zip(M,tr)]
    if not any(any(q)for q in M):continue
    print(k,'factor/diagonalizable',[(str(factor(q.charpoly().as_expr())),q.is_diagonalizable())for q in M],flush=True)
    O=[[str(v)for v in q.eigenvals()]for q in M]
    out.append(dict(k=k,chart=c['coordinate_chart'],generator=[[[str(v)for v in r]for r in q.tolist()]for q in M],eigenvalues=O))
    break
s=json.dumps(out,indent=2)+'\n';p=Path('scout-D1214-DPS48-D887-one-pole-torus-weights.json');p.write_text(s);print(sha256(s.encode()).hexdigest())
