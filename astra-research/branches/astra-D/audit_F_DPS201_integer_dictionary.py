"""Finite exact integral dictionary reassembly around the anchored DPS201 residual."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import math,json,sys
import numpy as np
import z3
from flint import nmod_mat
from audit_F_DPS201_punctured_strassen import rnorm
from audit_F_DPS201_rank17_local_torus import setup,apply
F=Path('../astra-F/rank48-public')
base='4x4x4_48_201'

def norm_atom(t):
    w,A=rnorm(t)
    return w,tuple(tuple(tuple(z) for z in f) for f in A)

def poly(C,t):
    y=Q(0)
    for x in reversed(C):y=y*t+Q(x)
    return y

def curve(X,t):
    y=[]
    for p,q in X['pade']:
        d=poly(q,t)
        if not d:return
        y.append(poly(p,t)/d)
    assert len(y)==384
    return [[y[24*j+8*i:24*j+8*i+8] for i in range(3)] for j in range(16)]

def tx(A):
    B=np.zeros(512,dtype=np.int64)
    for (i,u),(j,v),(k,w) in product(*A):B[64*i+8*j+k]=u*v*w
    return B

def pool():
    O={};groups=Counter()
    def add(T,g,maxc=16):
        for t in T:
            w,A=norm_atom(t)
            if w and all(A) and max(abs(y) for G in A for _,y in G)<=maxc:
                if A not in O:groups[g]+=1;O[A]=g
    for name in ('_residual_rank17_binary_verified_flip_gauge0_integral.json','_residual_rank17_binary_verified_flip_gauge0_sparse_integral.json'):
        add(json.load(open(F/(base+name)))['factors'],'integer base')
    rr=json.load(open(F/(base+'_residual_8cube.json')))
    add(rr['residual_rational_rank16'],'original rational')
    W=json.load(open('audit_F_DPS201_punctured_strassen_result.json'))
    for U in W['integer_variants']:add(U['local_factors'],'punctured Strassen')
    for p in F.glob(base+'_residual_verified_rational_curve_?_?_?_?.json'):
        q=json.load(p.open())
        for t in {Q(x,y) for x in range(-5,6) for y in range(1,7)}:
            V=curve(q,t)
            if V:add(V,'rational-line samples')
    I,C,g,W,V,_=setup()
    for p in product([Q(-2),Q(-1),Q(-1,2),Q(1,2),Q(1),Q(2)],repeat=3):
        F0=apply(g,I,C,W,V,p);add([F0[j] for j in I],'torus')
    out=dict(rollup=dict(groups),candidate_atoms=len(O))
    print(out,flush=True)
    Path('audit_F_DPS201_integer_dictionary_pool.json').write_text(json.dumps(dict(**out,atoms=[[[list(x) for x in f] for f in h] for h in O]),indent=2)+'\n')
    return list(O),np.asarray(rr['residual'],dtype=np.int64)

def main(maxweight=4):
    J=Path('audit_F_DPS201_integer_dictionary_pool.json')
    if J.exists():
        H=[[ [tuple(z) for z in u] for u in t] for t in json.load(open(J))['atoms']]
        Y=np.asarray(json.load(open(F/(base+'_residual_8cube.json')))['residual'],dtype=np.int64)
    else:H,Y=pool()
    A=np.asarray([tx(t) for t in H],dtype=np.int64).T
    # Keep a generous exact row subset; find independent rows mod mod avoids
    # encoding repeats. Any candidate must additionally pass all 512 integer equations.
    P,r=nmod_mat(A.shape[1],A.shape[0],(A.T%65521).ravel().tolist(),65521).rref()
    rows=[next(j for j in range(512) if P[i,j]) for i in range(r)]
    print('dictionary/rank/equations',A.shape[1],r,len(rows),flush=True)
    s=z3.Solver();s.set(timeout=45000)
    w=[z3.Int('w'+str(i)) for i in range(A.shape[1])]
    z=[z3.Bool('z'+str(i)) for i in range(A.shape[1])]
    for a,b in zip(w,z):s.add(a>=-maxweight,a<=maxweight,b==(a!=0))
    s.add(z3.PbLe([(u,1) for u in z],16))
    for j in rows:
        L=[int(c)*w[i] for i,c in enumerate(A[j]) if c]
        if L:s.add(z3.Sum(L)==int(Y[j]))
        else:assert not Y[j]
    r0=s.check();out=dict(dictionary=A.shape[1],rank_mod65521=r,allowed_abs_integer_weight=maxweight,support=16,result=str(r0))
    if r0==z3.sat:
        m=s.model();vv=np.array([m.eval(x).as_long() for x in w],dtype=np.int64)
        if not np.array_equal(A@vv,Y):
            out['holds_all_512']=False
        else:
            out['holds_all_512']=True
            out['terms']=[dict(w=int(t),factors=H[j]) for j,t in enumerate(vv) if t]
            print('INTEGER RESIDUAL WIN',len(out['terms']),flush=True)
    Path('audit_F_DPS201_integer_dictionary_result.json').write_text(json.dumps(out,indent=2)+'\n')
    print({k:v for k,v in out.items() if k!='terms'},flush=True)
if __name__=='__main__':main(*map(int,sys.argv[1:]))
